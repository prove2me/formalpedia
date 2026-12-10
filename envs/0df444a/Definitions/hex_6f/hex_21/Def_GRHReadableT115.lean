-- Prove2me | Definitions.hex_6f.hex_21.Def_GRHReadableT115
-- name    : GRHReadableT115
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:35:06.172417+00:00
-- url     : https://prove2.me/theorems/6f21872c-d659-5d4e-9208-f10b90e1f23d
-- title:
--   Definitions bundle GRHReadableT115 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 84 declarations of that development: 22 definitions, 2 inductive types or structures, 5 instances and 55 theorems. The definitions and types are `GRHReadable.New.Exchange.IsTargetBounded`, `GRHReadable.New.Exchange.RadicalCoord`, `GRHReadable.New.Exchange.ReadsAt`, `GRHReadable.New.Exchange.RepresentedBy`, `GRHReadable.New.Exchange.atRealPlace`, `GRHReadable.New.Exchange.hermitianPart`, `GRHReadable.New.Exchange.lineLevi`, `GRHReadable.New.Exchange.lineRadical`, `GRHReadable.New.Exchange.lineStabilizer`, `GRHReadable.New.Exchange.localDatum`, `GRHReadable.New.Exchange.namedVector`, `GRHReadable.New.Exchange.radicalHaar`, `GRHReadable.New.Exchange.radicalHomeomorph`, `GRHReadable.New.Exchange.radicalMeasure`, `GRHReadable.New.Exchange.radicalPoint`, `GRHReadable.New.Exchange.radicalSubgroup`, `GRHReadable.New.Exchange.splittingLine`, `GRHReadable.New.IsShortPair`, `GRHReadable.New.Space.adelicCombination`, `GRHReadable.New.Space.adelicPoints`, `GRHReadable.New.Space.rankOneMaps`, `GRHReadable.New.Space.ratPoints`, `GRHReadable.New.Space.subspaceMean`, `GRHReadable.New.shiftMatrix`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.Shimura.TraceFormula.MarkedDefiniteSums`, `Lib.SiegelWeil.SingularForms.CentreCoefficients`, `Lib.SiegelWeil.SingularForms.UnimodularCoefficients`, `Lib.SiegelWeil.Tower.ConstantTerm`, `Lib.SiegelWeil.Tower.LineTerms`, `Lib.Weil.DualPair.KernelDecay`, `Lib.Weil.DualPair.ShortIsotropicVectors`, `Lib.Weil.DualPair.ThetaIntegrals`, `Lib.Weil.DualPair.WeilAction`, `Lib.Weil.MixedModel.AdaptedSplitting`, `New.UpperBound.Seesaw.IntegralAsCosetSum`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT095` and `GRHReadableT097` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT135`, `GRHReadableT136`, `GRHReadableT137`, `GRHReadableT138`, `GRHReadableT140` and `GRHReadableT143`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting character on U(1), characters tamely ramified at split places, theta integrals

The subject is continuous characters of U(1)(𝔸), the norm-one adeles of a CM field E, with their
weights and tame parts (`New.AutChar.HasWeight`). Write x̄ for complex conjugation, w̄ for the place
conjugate to w, and υ for the splitting character of the Weil data (`New.WeilData`). The file first
computes the base change x ↦ μ(x / x̄) on local units. It then introduces characters tamely ramified
exactly at a set of split places, and defines the theta integral of a datum for an arbitrary pair
of characters.

## Main definitions and results

* `New.AutChar.HasWeight.baseChange_finPart_locIdele`: if μ has tame part ψ, w̄ ≠ w and ψ is trivial
  at w̄, the base change x ↦ μ(x / x̄) is given on local units at w by ψ_w.
* `New.AutChar.HasWeight.baseChange_finPart_locIdele_eq_one`: if w̄ = w and ψ_w is trivial, the
  base change is trivial on E_w^×.
* `New.WeilData.upsilonU1_hasWeight`, `New.WeilData.baseChange_upsilonU1`: on U(1), υ has weight 1
  and trivial tame part, and its base change is υ².
* `New.Exchange.SplitTameChar`: a character of positive weight, tamely ramified exactly on a
  nonempty set S of split places. `New.Exchange.SplitTameChar.semilocalChar` is its character at S.
* `New.Exchange.SplitTameChar.tameLocalChar`: the character at S is tame in the sense of
  `New.TameLocalChar`.
* `New.Exchange.thetaIntegral`: the integral over [U(T)] of the theta kernel of the dual pair
  (U(S), U(T)), for arbitrary characters a and b of U(1)(𝔸).

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.divStar`: The map x ↦ x / x̄ from ideles to norm-one adeles.

## Relation to the literature

The results of this file are known; see `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Base change at local units and the splitting character on U(1)

`New.locIdele` places any element of E_w^× at w in the ideles, with 1 at all other places.
-/

/-!
## Characters tamely ramified at split places, local data and theta integrals

The theta integral is defined for an arbitrary pair of characters of U(1)(𝔸). For a character
tamely ramified at split places, its character at the ramified places is shown to be tame.
-/

namespace New.Exchange

open _root_.NumberField _root_.Pi _root_.GRHReadable.New.Space _root_.GRHReadable.New.SemilocalField _root_.IsLocalRing _root_.WithZero _root_.MulChar

variable (E : Type) [Field E] [CMType E] [WeilData E]
  {F n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [SemilocalField F]
  (A : Set (FinPlace E)) (π : 𝔸f E →+* F) (S : Space E n s) (T : Space E n' s')
  (P : Finset (FinPlace E))

variable {E}

/-! ### Reading the components at a set of places -/

/-- π reads the components at A: A is disjoint from its conjugate, π is continuous with a
continuous additive section σ, σ(πx) being the A-part of x, and π(x) ∈ O iff x is integral
at A. -/
structure ReadsAt {E : Type} [Field E] [NumberField E] [IsCMField E] (A : Set (FinPlace E))
    (π : 𝔸f E →+* F) where
  /-- No place of `A` has its conjugate in `A`. -/
  disjoint_star : A.IsConjDisjoint
  /-- `π x` lies in the subring `SemilocalField.O` exactly when `x` is integral at the places of
  `A`. -/
  mem_iff (x : 𝔸f E) : π x ∈ O ↔ idem A * x ∈ Ô E
  /-- `π` is continuous and has a continuous additive section `σ`, with `σ (π x)` the part of `x` at
  the places of `A`. -/
  exists_section :
      Continuous π ∧
      ∃ σ : F →+ 𝔸f E, Continuous σ ∧ (∀ y : F, π (σ y) = y) ∧ ∀ x : 𝔸f E, σ (π x) = idem A * x

variable {μ : InfinitePlace E → ℤ} {P A π} (𝔠 : SplitTameChar E μ) (a b : AutChar E)
  (f : 𝒮 (S.hom T)) (v : Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns s s'))))
  (Ψ : _ → ℂ) (i : P)

omit [WeilData E] in
/-- If `π` reads the components at `A`, then `π` composed with complex conjugation reads the
components at the conjugate places `star ⁻¹' A`. -/
lemma ReadsAt.star (h_read : ReadsAt A π) : ReadsAt (star ⁻¹' A) (π.comp (starRingEnd (𝔸f E))) := by
  -- the new section is the conjugate of the old one; conjugation moves `idem A` to the
  -- idempotent of the conjugate places (`star_idem`)
  obtain ⟨h_dis, h_mem, hπ, σ, hσ, h_sect⟩ := h_read
  have h_dis_star : (Star.star ⁻¹' A).IsConjDisjoint := by grind
  refine ⟨h_dis_star, ?_, hπ.comp continuous_star, .comp (starRingEnd (𝔸f E)) σ, hσ.star, ?_⟩
  · -- `star x` is integral at `w` exactly when `x` is integral at `star w`
    grind [idem_mul_mem_Ô, v_star_apply, star_star, starRingEnd_apply, π.comp_apply]
  · simp [h_sect, star_idem, starRingEnd_apply]

omit [WeilData E] in
/-- The projection to the ramified places of `𝔠` reads the components there. -/
lemma SplitTameChar.readsAt : ReadsAt 𝔠.ramifiedPlaces (evalPlaces 𝔠.ramifiedPlaces) := by
  -- the section is extension by zero
  have h_dis : (𝔠.ramifiedPlaces : Set (FinPlace E)).IsConjDisjoint := by grind [star_notMem]
  refine ⟨h_dis, ?_, by fun_prop, adeleOfLocal 𝔠.ramifiedPlaces, continuous_adeleOfLocal _,
    evalPlaces_adeleOfLocal _, adeleOfLocal_evalPlaces _⟩
  simp [mem_O_locProd, idem_mul_mem_Ô]

/-- The vector of 𝒮(Hom(S,T)) obtained from the vacuum by applying the operator
`New.Space.schrodingerOp`, for the places A, of the function y ↦ Ψ(π y) on finite adelic matrices,
π acting entrywise. The argument of type `ReadsAt A π` only records that `π` reads the components
at `A`. -/
abbrev namedVector (Ψ : Matrix n' n F → ℂ) (_h_read : ReadsAt A π) : 𝒮 (S.hom T) :=
  (S.hom T).schrodingerOp A (fun y ↦ Ψ ((vecToMatrix y).map π)) (S.hom T).vacElem

/-- The datum in 𝒮(Hom(S,T)) with real part v, the function Ψ of the components at the places A read
through π, and the vacuum elsewhere. -/
abbrev localDatum (Ψ : Matrix n' n F → ℂ) (r : ReadsAt A π) : 𝒮 (S.hom T) :=
  (S.hom T).integrated v (delta% namedVector S T Ψ r)

/-! ### Units at the places of P -/

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.MarkedDefiniteSums
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# For a function with a cuspidal type at one place, marked and definite orbit sums agree

* `New.Variety.finsum_orbits_eq_zero_of_free_of_blocks`: a sum over orbits vanishes if it vanishes
  on each block of a partition that the group permutes, with finite support there, and the
  stabiliser of each point where it is non-zero is trivial.
* `New.Variety.finsum_markedTerm_eq_finsum_definiteTerm`: the marked and the definite sums agree for
  every weight; `New.Variety.finsum_countTerm_marked_eq_definite` says this in terms of `countTerm`.

Idea: both sums run over the classes of triples `(xK, y, μ)` under `GL n E`. Classes with
irreducible characteristic polynomial are matched by a change of signs. For a reducible one, an
idempotent at the split place gives a unipotent group, whose orbits cut the triples into blocks;
translation along it multiplies the terms by a value of the character that is not 1, so they sum to
zero on each block.

Notions from other files:
* `New.Variety.MarkedTriple`: triples `(xK, y, μ)` of an adelic coset, an element `y` of `GL n E`
  and an index `μ` of an eigenvalue of `y`.
* `New.Variety.countTerm`: the term `f(x⁻¹ y⁻¹ x K) * u(charpoly y, μ)` of the class of
  `(xK, y, μ)` if `IsSignedFrame x (eigenReflection ε y μ)` holds (the sign condition), else `0`;
  `ε = True` gives the marked count and `ε = False` the definite count.
* `New.Variety.conjAtSplit`: places an element of `GL n` over the completion at a split place `w₀`
  in the adelic similitude group; `New.Variety.dualComponent` is a left inverse.
* `New.Variety.IsRegularHecke`: `f(x⁻¹ y⁻¹ x K) ≠ 0` forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsCuspidalType`: for every idempotent matrix `e ≠ 0, 1`, the character `χ` is
  non-trivial on the elements of `J` in the unipotent group `1 + e M_n (1 - e)`.

## Relation to the literature

Known result: Simple trace formula on a definite group, with vanishing non-elliptic terms. This
file proves the comparison of orbit sums that is used, for unitary similitudes at a neat level, with
Haar integrals replaced by finite sums over cosets. The non-elliptic terms cancel for a regular test
function with a cuspidal type at one split place; the elliptic terms match for n odd.
Source: Dummigan, A simple trace formula for algebraic modular forms, Exp. Math. 22 (2013); Arthur
and Clozel, Simple algebras, base change and the advanced theory of the trace formula (1989), ch. 1
§2, after Deligne and Kazhdan.
-/

open _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.MulAction _root_.Pointwise _root_.Multiplicative

noncomputable section

namespace New.Variety

/-! ### Sums over blocks and cosets -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

lemma orbit_mk_smul (z : Γ) (p : X) : (⟦z • p⟧ : orbitRel.Quotient Γ X) = ⟦p⟧ :=
  Quotient.sound (mem_orbit p z)

end Orbits

/-! ### An idempotent that is a polynomial in the element, and its radical -/

/-! ### The blocks of triples -/

/-! ### The classes with reducible polynomial -/

/-! ### The classes with irreducible polynomial -/

/-! ### The comparison -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.CentreCoefficients
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier coefficients along the centre of a unipotent radical and their partial means

This file studies the Fourier coefficients `New.Space.Splitting.centreCoeff` of a continuous
function f on the adelic unitary group of W that is left invariant under the rational points. The
coefficients are taken along the centre of the unipotent radical of the stabiliser of an isotropic
frame. The splitting `A` splits off a hyperbolic plane with isotropic vectors u, u', `B` splits off
a frame of p vectors from its complement, and `D` splits off the image k of that frame in W. The
shifts n₊(a), n₋(b) move u and u' along k. The file studies the partial mean f⁺ of the coefficient
along `D` at a p×p matrix T over the shifts n₋(b), and the function φ⁺_g(a) = f⁺(n₊(a) g).
Exchanging u and u' gives f⁻ and φ⁻_g; the functions φ⁺_g and φ⁻_g behave like a function and its
Fourier transform. The file also defines equivariant lifts of local data and representability at the
infinite places for comparing theta integrals.

## Main definitions and results

* `New.Exchange.IsEquivariantLift`: a linear map from local data at `𝔠.ramifiedPlaces` to functions
  on the unitary group of `X`, sending a given submodule of Schwartz–Bruhat functions to automorphic
  functions.
* `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`,
  `New.Space.Splitting.shiftedMean`: the shifts n₊(a), the partial mean f⁺ and the function φ⁺_g.
* `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
  `New.Space.Splitting.shiftedMean_symm_eq_smul`: for det T ≠ 0, a relation φ⁺_{g'} = c φ⁺_g passes
  to the coefficients along `D` at the points n₋(b) n₊(a) g and to φ⁻.
* `New.Space.Splitting.partialMean_radicalElement_mul`: singularity. Let f⁺ be invariant under the
  shears at a nonempty set of finite places (`New.Space.Splitting.ShearInvariant`) at all points
  that fix e·k for an adele e (`New.Space.Splitting.frameStabilizer`). Then f⁺(h g) = f⁺(g) for h in
  the adelic radical of the stabiliser of the line of u, whenever g and h g fix e·k. The proof
  compares f⁺ with `New.Space.Splitting.borderedCentreCoeff`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; `W.Γ` is the group of rational points
  x⁻¹ U(J)(E) x in the adelic unitary group `New.G`.
* `New.Space.Splitting`: a decomposition W = (lE^p ⊕ kE^p) ⊥ iW₀ with dual isotropic frames l, k.
* `New.Space.Splitting.radicalCentre`: z(M) = 1 + k(M − M*)k*ε (ε the standard form), an element of
  the centre of the unipotent radical of the stabiliser of the frame k.
* `New.Exchange.SplitTameChar`: a character of [U(1)] of a given weight, positive at every infinite
  place, with tame part non-trivial exactly on a non-empty finite set S of places disjoint from its
  conjugate.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
-/

/-!
## Laws of the Fourier coefficients along the centre of the radical

In this section `H` is the splitting and `D` the function.
-/

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n b m : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

section

variable {E : Type} [Field E] [NumberField E] (x : Matrix n b (𝔸 E))

/-- The complex matrix of components of the adelic matrix x at the infinite place v. -/
abbrev atRealPlace (v : InfinitePlace E) : Matrix n b ℂ := x.map fun a ↦ a.1 v

/-- An adelic b × b matrix T is represented by the signs t if at every infinite place its component
has the form cᴴ diag(t) c for some complex matrix c. -/
def RepresentedBy (t : b → ℤˣ) (T : Matrix b b (𝔸 E)) : Prop :=
  ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ, cᴴ * signMatrix t * c = atRealPlace T v

end

end New.Exchange

namespace New.Space.Splitting

/-!
## Coordinates of opposite and composite splittings

A splitting `H : W.Splitting W₂ p` consists of dual isotropic frames `k`, `l` of p vectors and an
embedding of the orthogonal complement `W₂`. Below, `A : W.Splitting W₀ Unit` splits off one line,
`B : W₀.Splitting W₂ p` splits `W₀`, and `A.comp B` is the splitting of `W` whose frame is the line
of `A` followed by the frame of `B`.
-/

/-!
## Shifts of an isotropic line and partial means

The splitting `A` splits off a hyperbolic plane with isotropic vectors u (its frame) and u' (the
frame of `A.symm`), and the frame k of `D` is the image in W of the frame of `B`. The shifts
n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` move u and u' along k. Each statement
about `A` has a second form for `A.symm`, with the two signs exchanged.
-/

section PartialMeans

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

lemma lineShift_add (a b : Matrix Unit p (𝔸 E)) :
    A.lineShift B (a + b) = A.lineShift B a * A.lineShift B b := by
  simp [lineShift, ← AddChar.map_add_eq_mul, fromBlocks_add]

end PartialMeans

/-!
## Singularity of the partial mean

Invariance under the shears at a nonempty set of places spreads, by strong approximation for the
additive group, first to the centre of the radical for `A` and then to the whole radical.
-/

end New.Space.Splitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.WeilAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laws of the Weil action of a pair: translations, real points, levels, rational maps

Let `S`, `T` be hermitian spaces (`New.Space`). A pair `p = (g, h)` of adelic points of their
unitary groups acts on `Hom(S, T)` by `x ↦ h x g⁻¹` (`New.G.onHom`). It acts on the Weil
representation of `Hom(S, T)` by `New.pairWeil S T a b p`, the Weil operator times
`New.pairChar a b p = a (det h) / b (det g)`. The file proves that this action preserves the inner
product. It also describes the action of the real points `(x, y)` of the two unitary groups of signs
`s`, `s'` on the Fock space. It then writes maps, the Heisenberg cocycle and the Heisenberg
operators of `Hom(V, V')` in rational coordinates and defines theta lifts.

## Main definitions and results

* `New.pairWeil_of_mem_Gamma`: rational points (`New.Space.Γ`) act by `f ↦ f (h⁻¹ · g)`.
* `New.pairTheta_mul`, `New.continuous_pairTheta`: the theta kernel `New.pairTheta` satisfies
  `pairTheta S T a b f (p * q) = pairTheta S T a b (pairWeil S T a b q f) p`, and it is continuous.
* `New.realPairWeil γ γ'`: the representation on the Fock space `New.PairFock E s s'` of
  `Hom(S, T)`. It is the oscillator operator of `z ↦ y z x⁻¹` times `det y ^ γ * det x ^ (-γ')` at
  each place.
* `New.pairWeil_integrated`, `New.pairWeil_integrated_all`: on `New.Space.integrated _ v f`, the
  vector `f` with its real vacuum replaced by `v`, real points act on `v` by `New.realPairWeil` and
  finite points act on `f`.
* `New.exists_level_pairWeil`: a datum in the finite part `New.Space.finitePart` of `Hom(S, T)` (the
  span of finite Heisenberg translates of the vacuum) is fixed under `New.pairWeil` by a product of
  open subgroups of the two finite adelic unitary groups.
* `New.Space.IsThetaLift`: a family of maps between spaces of forms computes the theta integrals
  between standard positive spaces.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.GInf E s`: the real points, one complex unitary group `U(diag s)` for each infinite place;
  `New.homSigns s s'` is the sign vector `(i, j) ↦ s' i * s j` of `Hom(S, T)`, and `New.realSigns`
  repeats a sign vector at every infinite place.
* `New.Fock.realWeil`: The Weil representation of U(ε) on the Fock space `𝓕 ε`; its multiplier
  `New.Fock.realMultiplier u` is the conjugate of the determinant of the negative block of u.
* `New.blockDiagAlg ε`: the complex matrices that commute with `diag ε`, that is, the block
  diagonal matrices for the partition of the indices by sign; `New.principalMinor y p` is the
  determinant of the block of `y` on the indices that satisfy `p`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places; `New.Space.Γ` is the group
  of rational points of its unitary group, inside `New.G`.
* `New.AutChar E`: the continuous characters of the norm-one adeles `U(1)(𝔸)` that are trivial on
  rational points; `a`, `b` are such characters.
* `New.Space.hom`: The space `Hom(S, T)` of `n' × n` matrices, indexed by pairs (row, column);
  `New.matrixToVec` reads a matrix as a vector on these pairs.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.Fock.OscillatorPair`,
`Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.Periods.Unfolding` for sources.
-/

noncomputable section

namespace New

/-!
## Basic laws, translation law and continuity of theta kernels

* `New.G.onHom_mulVec`, `New.G.det_onHom`, `New.G.onHom_mem_Gamma`: matrix, determinant and
  rationality of `New.G.onHom p`.
-/

section PairBasic

open _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Kronecker _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New.Space _root_.GRHReadable.New.G

variable {E m m' l l' R : Type*} [Field E] [CMType E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (p : G E s × G E s') (g : G E s)

/-! ### Matrices as vectors on pairs of indices -/

variable [WeilData E]

/-! ### The Weil action of the pair and the theta kernel -/

attribute [local simp] _root_.GRHReadable.New.kronecker_mulVec_eq_matrixToVec
attribute [local simp] _root_.GRHReadable.New.pairWeil_apply
/-- The translation law of the theta kernel: translating the point by `q` on the right is acting
on the datum by `q`. -/
lemma pairTheta_mul (f : 𝒮 (S.hom T)) (p q : G E s × G E s') :
    pairTheta S T a b f (p * q) = pairTheta S T a b (pairWeil S T a b q f) p := by
  simp [pairTheta]

end PairBasic

/-!
## The real Weil action of a pair and the kernel property

Real points `(x, y)` of a pair of unitary groups of signs `s`, `s'` act on the Fock space of
`Hom(S, T)`.

* `New.realPairWeil_polyVector`: block diagonal points (`New.blockDiagAlg`) act on the vector
  `New.Fock.polyVector _ P` of a polynomial `P` by a substitution and a character.
* `New.realPairWeil_vacVector`: they act on the vacuum by that character.
-/

section PairReal

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {γ γ' : NumberField.InfinitePlace E → ℤ} [WeilData E]
  (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- Let the character `a` have weight `γ` (with tame part `ψ`). For a Fock vector `v` and `f` in
𝒮(`S.hom T`), let v ⊗ f = ∫ v(y) ϱ(y)f dy be the integrated Heisenberg action
(`New.Space.integrated`). For an archimedean point h ∈ G_∞(s′), taken with trivial finite part and
paired with 1 in the first group, `New.pairWeil S T a b` sends v ⊗ f to (Ω(1,h)v) ⊗ f with
Ω = `New.realPairWeil γ 0`; no weight of `b` is needed. -/
lemma pairWeil_integrated_right {S : Space E n s} {T : Space E n' s'} (a b : AutChar E)
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)} [ha : HasWeight a γ ψ]
    (h : GInf E s') (v : Model (realHeisenberg (realSigns E (homSigns s s')))) :
    pairWeil S T a b (1, h, 1) (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ 0 (1, h) v) f := by
  simp [← Submonoid.one_def, pairWeil, G.onHom_eq, HasWeight.apply_eq, Prod.mk_one_one,
    omega_integrated, realPairWeil, pairHomInf, MonoidHom.pi]

end PairReal

/-! ## Open levels fixing finite data -/

end New

/-!
## Maps in rational coordinates, Heisenberg cocycle and theta lifts

A space (`New.Space`) has a Gram matrix `J` over `E` and an adelic point `x`. The Weil
representation of `Hom(V, V')` is written in the adelic coordinates that the points give.

* `New.Space.homAtPoint`: passes from a matrix `w` in rational coordinates to `x'⁻¹ w x`.
* `New.Space.homBicharacter_eq`: the Heisenberg bicharacter in rational coordinates is the
  standard character of a trace.
* `New.Space.homHeisenbergOp`: the Heisenberg operator of a matrix in rational coordinates.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.AdaptedSplitting
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages

A splitting `D : V'.Splitting V p` (`New.Space.Splitting`) writes a hermitian space `V'` as `V` plus
`p` hyperbolic planes, by dual isotropic frames `D.l`, `D.k` and an isometry `D.i`. An adelic matrix
is `New.Exchange.IsOrthoIntegral` if it has orthonormal columns at the infinite places and integral
finite part. The splitting `D` is adapted, `New.Exchange.IsBaseAdapted D`, if its adelic frame
`(l, k, i)` has this property.

## Main definitions and results

* `New.hyperbolicSplitting`: the hyperbolic space `New.hyperbolicSpace E p` splits
  (`New.Space.Splitting`) over the zero space `New.stdSpace E Empty`. Here `l` is the first `p`
  basis vectors and `k` is the last `p` basis vectors.
* `New.Exchange.removePlanes`: the tautological splitting over V of the sum
  `New.Exchange.hyperbolicSum` of hyperbolic planes and V. An instance shows that the tautological
  splitting is adapted.
* `New.Exchange.adaptedHomBasis`: the change of basis `(x⁻¹)ᴴ ⊗ 1` given by the adelic frame `x` of
  `T`.
* `New.Exchange.homSlice_eq_adapted_slice`: the term `A.homSlice T x` is a mixed term of
  `A.homSource T`, after the change of basis `adaptedHomBasis p T`.
* `New.Exchange.isAdapted_homSource`: if `A` is adapted, `A.homSource T` is adapted in the basis
  `adaptedHomBasis p T`.
* `New.Exchange.exists_isBaseAdapted_reindex`,
  `New.Exchange.exists_isBaseAdapted_comp_removePlanes`: an adapted splitting with a single plane
  (`e : Unit ≃ p`) can be reindexed by `Unit`. An adapted splitting can be factored through `V` plus
  some of the planes.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames (`frameAt`) is `IsOrthoIntegral`.
* `New.Space.Splitting.homSource`: From a splitting (k, l, ι) of V over V₀, the splitting of
  Hom(V,T) over Hom(V₀,T) with frames J_T⁻¹⊗(kᴴJ)ᵀ, 1⊗(lᴴJ)ᵀ, 1⊗(J₀⁻¹ιᴴJ)ᵀ.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
* `New.Space.Splitting.kCoord`, `lCoord`: the adelic matrices lᴴε, kᴴε (ε = `stdForm`), which send
  la + ιw + kb to b and to a; `iCoord`, built from ιᴴε and the signs, sends it to w.
* `New.Space.Splitting.homSlice`: `A.homSlice T x` is the zero term of `A.homSource T` after the
  Heisenberg operator of the map `x * A.kCoord` in `Hom(W', T)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

/-! ## The hyperbolic space as a splitting over the zero space -/

namespace New.Exchange

/-! ## Adapted splittings and the removal of all hyperbolic planes -/

/-!
## Adapted splittings of Hom spaces

Here `A` is a splitting of `W'` over `W`, `T` is a space, and `A.homSource T` is the induced
splitting of `Hom(W', T)`.
-/

/-!
## Composition, reindexing and staging of adapted splittings

Bookkeeping for removing hyperbolic planes from a hermitian space in several steps.
-/

section AdaptedStages

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Fintype _root_.Equiv

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n m p q n₁ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n₁] [DecidableEq n₁]
  {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s} (D : V'.Splitting V p)

/-- If `D` is adapted, so is `D.symm`, the splitting with the frames `k` and `l` exchanged. -/
instance instIsBaseAdaptedSymm [hD : IsBaseAdapted D] : IsBaseAdapted D.symm where
  isOrthoIntegral := by
    -- Exchanging `k` and `l` permutes the columns of the adelic frame.
    have h_frame : (D.symm.lAdelic.fromCols D.symm.kAdelic).fromCols D.symm.iAdelic =
        ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id (Sum.map Sum.swap id) *
          (1 : Matrix ((p ⊕ p) ⊕ n) ((p ⊕ p) ⊕ n) (𝔸 E)) := by aesop
    exact hD.isOrthoIntegral.of_eq_submatrix_mul (Sum.map Sum.swap id) .one h_frame

/-- Let `D` be an adapted splitting of `V'` over `V` with a single hyperbolic plane, given by
`e : Unit ≃ p`. Then there is an adapted splitting indexed by `Unit` with the same embedding `i`,
whose frame `k` is that of `D` reindexed by `e`. -/
lemma exists_isBaseAdapted_reindex [hD : IsBaseAdapted D] (e : Unit ≃ p) :
    ∃ A' : V'.Splitting V Unit, IsBaseAdapted A' ∧ A'.k = D.k.submatrix id e ∧ A'.i = D.i := by
  -- Reindex the columns of the frame `(l, k, i)` of `D` along `e`.
  let ε : (Unit ⊕ Unit) ⊕ n ≃ (p ⊕ p) ⊕ n := (e.sumCongr e).sumCongr (.refl n)
  let M : Matrix m ((p ⊕ p) ⊕ n) E := (D.l.fromCols D.k).fromCols D.i
  have h_gram : (M.submatrix id ε)ᴴ * V'.J * M.submatrix id ε = (hyperbolicSum Unit V).J := by
    rw [← Matrix.submatrix_conjTranspose_mul_mul, D.gram_eq_hyperbolicSum]
    aesop (add simp hyperbolicSum)
  let A' : V'.Splitting V Unit :=
    splittingOfGram (M.submatrix id ε) h_gram (by rw [card_congr e, D.card_eq])
  have h_frame : (A'.lAdelic.fromCols A'.kAdelic).fromCols A'.iAdelic =
      ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id ε *
        (1 : Matrix ((Unit ⊕ Unit) ⊕ n) ((Unit ⊕ Unit) ⊕ n) (𝔸 E)) := by
    aesop
  exact ⟨A', ⟨hD.isOrthoIntegral.of_eq_submatrix_mul ε .one h_frame⟩, rfl, rfl⟩

/-- Let `D` be an adapted splitting (`IsBaseAdapted`) of `V'` over `V` with `card p` hyperbolic
planes. A splitting is a Witt decomposition with isotropic frames `l`, `k` and an embedding `i` of
`V`. Adapted means the adelic matrix of `l`, `k`, `i` has orthonormal columns at every infinite
place and integral entries at every finite place. For any `e : n₁ ⊕ q ≃ p`, there is an adapted
splitting `A₁` of `V'` over `hyperbolicSum q V` with `card n₁` planes such that
`A₁.comp (removePlanes q V)` has frame `k` equal to `D.k` reindexed by `e` and embedding `i` equal
to `D.i`, where `removePlanes q V` is the tautological splitting of `hyperbolicSum q V` over `V`
with `card q` planes. -/
lemma exists_isBaseAdapted_comp_removePlanes [hD : IsBaseAdapted D] (e : n₁ ⊕ q ≃ p) :
    ∃ A₁ : V'.Splitting (hyperbolicSum q V) n₁,
      IsBaseAdapted A₁ ∧
      (A₁.comp (removePlanes q V)).k = D.k.submatrix id e ∧
      (A₁.comp (removePlanes q V)).i = D.i := by
  -- Regroup the columns of the frame `(l, k, i)` of `D`: first the planes indexed by `n₁`, then
  -- those indexed by `q` together with `V`.
  let ε : (n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n ≃ (p ⊕ p) ⊕ n :=
    (sumAssoc (n₁ ⊕ n₁) (q ⊕ q) n).symm.trans
      (((sumSumSumComm n₁ n₁ q q).trans (e.sumCongr e)).sumCongr (Equiv.refl n))
  let M : Matrix m ((p ⊕ p) ⊕ n) E := (D.l.fromCols D.k).fromCols D.i
  have h_gram : (M.submatrix id ε)ᴴ * V'.J * M.submatrix id ε =
      (hyperbolicSum n₁ (hyperbolicSum q V)).J := by
    -- It is the Gram matrix of `(l, k, i)`, with rows and columns reordered by `ε`.
    rw [← Matrix.submatrix_conjTranspose_mul_mul, D.gram_eq_hyperbolicSum]
    simp [← ext_iff, ε, sum, hyperbolicSum, Matrix.one_apply]
  have h_card : card m = card ((q ⊕ q) ⊕ n) + 2 * card n₁ := by
    simp +arith [D.card_eq, ← card_congr e]
  let A₁ : V'.Splitting (hyperbolicSum q V) n₁ := splittingOfGram (M.submatrix id ε) h_gram h_card
  -- The change of frame: `1` on the planes indexed by `n₁`, the base point of hyperbolic space
  -- on the planes indexed by `q`, and `1` on `V`.
  let C : Matrix ((n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n) ((n₁ ⊕ n₁) ⊕ (q ⊕ q) ⊕ n) (𝔸 E) :=
    fromBlocks 1 0 0 (fromBlocks (hyperbolicSpace E q).x.val 0 0 1)
  have h_C : IsOrthoIntegral C := .block_diag .one
    (isOrthoIntegral_hyperbolicSpace.left.block_diag .one)
  have h_frame : (A₁.lAdelic.fromCols A₁.kAdelic).fromCols A₁.iAdelic =
      ((D.lAdelic.fromCols D.kAdelic).fromCols D.iAdelic).submatrix id ε * C := by
    simp [← ext_iff, Matrix.mul_apply, ε, A₁, M, C, sum, splittingOfGram, toCols₁, toCols₂, lAdelic,
      hyperbolicSum, kAdelic, iAdelic, ratMap, Matrix.one_apply]
  refine ⟨A₁, ⟨hD.isOrthoIntegral.of_eq_submatrix_mul ε h_C h_frame⟩, ?_⟩
  -- The composite has the frame `k` of `D`, reindexed by `e`, and the embedding `i` of `D`.
  simp [← ext_iff, Matrix.mul_apply, ε, A₁, M, removePlanes, splittingOfGram, toCols₁, toCols₂,
    Splitting.comp, Matrix.one_apply]

end AdaptedStages

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.UnimodularCoefficients
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Singular forms governed by unimodular coefficients

The file first computes how conjugation scales Haar measure on the hermitian `1 × 1` matrices, which
parametrise the centre of the unipotent radical of the stabiliser of an isotropic line. Its main
result, after Freitag, concerns an automorphic function `f` that is right invariant under the
integral points supported on `S ∪ S̄` and whose partial means along extra isotropic lines are
invariant under shears; `S` is a set of finite places away from the level of `f`. Suppose the
Fourier coefficient of `f` at an invertible `T` vanishes at the points that act on the frame by a
matrix `γ` on `S ∪ S̄` and by `1` elsewhere, where the normalised index `δ⁻¹ γᴴ T γ` is unimodular
on `S ∪ S̄` and `δ = ȷκκ̄`. Then this coefficient vanishes at all points that fix the frame off
`S ∪ S̄`. Lattices on `S ∪ S̄` are given by matrices `γ` whose columns span them.

## Main definitions and results

* `New.Exchange.closurePart`: the endomorphism that keeps the components on `S ∪ S̄` and replaces
  all others by 1.
* `New.Exchange.StraightPoint`, `New.Exchange.exists_straightPoint`: points whose lattice splits
  along the two isotropic lines, and the straightening of a point by singularity.
* `New.Exchange.centreCoeff_eq_zero_of_unimodular`: the vanishing theorem.

Notions from other files:
* `New.Space.Splitting`: a decomposition of a hermitian space into two dual isotropic frames k, l
  and an orthogonal complement with inclusion ι and form ε₀; `A.symm` exchanges k and l, and
  `A.comp B` has the frame (k_A, ι_A k_B).
* `New.Space.Splitting.radicalElement`: For adelic c (n₀×p, where n₀ indexes the complement) and b
  (p×p), the element of G with k ↦ k, ι ↦ ι + kc*ε₀, l ↦ l − ιc − k(½ȷ⁻¹(b + b*) + ½c*ε₀c).
* `New.Space.Splitting.lineShift`: n₊(a) = `A.lineShift B a` shifts the isotropic vector u of A to
  u − ι k_B aᴴ; n₋(b) = `A.symm.lineShift B b` shifts that of `A.symm`.
* `IsBaseAdapted`: the frames of a splitting are orthonormal at the infinite places and integral at
  the finite ones. `stdLevel E n` consists of the points that are integral at the finite places.
* `New.Space.Splitting.partialMean`, `New.Space.Splitting.shiftedMean`: f⁺(g) is the mean over b of
  the coefficient of f along D at T at n₋(b) g, and φ⁺_g(a) = f⁺(n₊(a) g); f⁻ and φ⁻ are those for
  `A.symm`.
* `New.Space.Splitting.frameStabilizer`: the points that fix a given multiple of the frame of D.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Singular forms are governed by their coefficients at unimodular indices. Here the
setting is adelic, unitary and not holomorphic, and singularity comes from invariance under shears
at a nonempty set of places. The result here is the vanishing criterion
`centreCoeff_eq_zero_of_unimodular`, proved by choosing a point at which the denominator of the
inverse determinant of the index is least. Source: E. Freitag, Singular Modular Forms and Theta
Relations, Lecture Notes in Math. 1487, Springer 1991; see also J.-S. Li, Automorphic forms with
degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

The tower property for the constant term of a theta lift along an isotropic line is in
`Lib.SiegelWeil.Tower.LargeSideConstantTerm`.
-/

noncomputable section

namespace New.Exchange

/-! ## Haar measure on the centre of the radical of an isotropic line -/

section LineRadical

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {m : Type} [Fintype m] [DecidableEq m] {t : m → ℤˣ}

instance instCompactSpaceSubtypeGMemSubgroupMaxCompact : CompactSpace (maxCompact E t) := isCompact_iff_compactSpace.1 isCompact_maxCompact

/-- Let `μ` be a Haar measure on the hermitian `1 × 1` matrices over the adeles, and let `a` be
invertible. The push-forward of `μ` under `x ↦ a x a*` is `μ` scaled by the inverse of the idelic
absolute value of `det a`. -/
lemma map_conjugate_selfAdjoint {a : GL Unit (𝔸 E)}
    (μ : Measure (selfAdjoint (Matrix Unit Unit (𝔸 E)))) [IsAddHaarMeasure μ] :
    μ.map (β := selfAdjoint (Matrix Unit Unit (𝔸 E)))
        (fun b : selfAdjoint (Matrix Unit Unit (𝔸 E)) ↦
          ⟨a.val * b.val * star a.val, IsSelfAdjoint.conjugate b.property a.val⟩) =
      ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ := by
  -- A 1×1 matrix `z` is a pair of hermitian ones, `z + z*` and `j z + (j z)*`, and `z ↦ a z a*`
  -- acts on both by the given map. It scales the measure on matrices by `|a a*|⁻¹ = |a|⁻²`, so
  -- `μ × μ` is scaled by `|a|⁻²`; on squares `s ×ˢ s` take the square root.
  have : IsAddHaarMeasure (μ.prod μ) := prod.instIsAddHaarMeasure μ μ
  let conj (b : selfAdjoint (Matrix Unit Unit (𝔸 E))) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
    ⟨a.val * b.val * star a.val, b.property.conjugate a.val⟩
  let e : selfAdjoint (Matrix Unit Unit (𝔸 E)) × selfAdjoint (Matrix Unit Unit (𝔸 E)) ≃ₜ+
      Matrix Unit Unit (𝔸 E) :=
    { toFun := fun (p, q) ↦ toAdele (2⁻¹ : E) • (toAdele (j⁻¹ : E) • q + p)
      invFun z := (⟨z + star z, .add_star_self z⟩,
        ⟨toAdele (j : E) • z + star (toAdele (j : E) • z), .add_star_self _⟩)
      -- both inverses: expand, using `star j = -j`, and compare the scalar coefficients
      left_inv _ := by
        simp [Subtype.ext_iff, Prod.ext_iff]
        constructor <;> match_scalars <;> grind
      right_inv _ := by
        simp
        match_scalars <;> grind
      map_add' _ _ := by simp [add_add_add_comm] }
  have h_semiconj (x : selfAdjoint (Matrix Unit Unit (𝔸 E)) ×
      selfAdjoint (Matrix Unit Unit (𝔸 E))) :
      e (Prod.map conj conj x) = a.val * e x * (star a).val := by
    simp [e, conj, Matrix.mul_add, Matrix.add_mul]
  have h_prod : (μ.prod μ).map (Prod.map conj conj) =
      ENNReal.ofReal (ideleAbs ((star a).det ^ Fintype.card Unit * a.det))⁻¹ • μ.prod μ :=
    map_addHaar_eq_smul_of_semiconj _ e h_semiconj (by fun_prop)
      (volume_map_mul_mul_adele a (star a))
  refine Measure.ext fun s _ ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc μ.map conj s ^ 2 = (μ.prod μ).map (Prod.map conj conj) (s ×ˢ s) := by
        rw [sq, ← prod_prod, map_prod_map] <;> fun_prop
    _ = (ENNReal.ofReal (ideleAbs a.det)⁻¹ • μ) s ^ 2 := by
      simp [h_prod, sq, mul_mul_mul_comm _ (μ _)]

end LineRadical

/-!
## Singular forms and unimodular coefficients

The proof takes a point with the least value of a subgroup index that measures how far the
determinant of the normalised index is from a unit.
-/

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coordinates on a line parabolic and Poisson's formula for terms along lines

This file concerns the stabiliser of an isotropic line in a hermitian space `V'`, split by
`D : V'.Splitting V Unit` into a hyperbolic plane and `V`. It gives coordinates on the unipotent
radical and on the Levi factor of this stabiliser.

## Main definitions and results

* `New.Exchange.lineTerm`: two families, indexed by an adele, of operators from `Hom(W', V')` data
  to those of `Hom(W, V)`: a rank-one translation, then both zero terms.
* `New.Exchange.lineTerm_pairWeil_levi`: if the line of `W'` is fixed or `W` and `V` have equal
  rank, they intertwine the Weil representations `New.pairWeil` on Levi elements, up to a scalar and
  a rescaling of the adele.
* `New.Exchange.tsum_lineTerm`: the theta sums over `E` of the two families agree, since they are
  the two mixed models of one hyperbolic plane.
* `New.Exchange.lineTermSplitting`, `New.Exchange.frameAt_lineTermSplitting`: the splittings behind
  the two models, and their frames.

Notions from other files:
* `New.Space`: a hermitian space over `E` with Gram matrix `J` and an adelic frame `x` that
  diagonalises `J` at every place; `𝒮 V` is its data space and `θ V` the theta functional on it.
* `New.Space.Splitting`: for `D : V.Splitting V₀ p`, dual isotropic frames `k`, `l` indexed by `p`
  and an isometric embedding `i` of `V₀` orthogonal to both, which together fill `V`.
* `New.Space.Splitting.zeroTerm`: the map `𝒮 V → 𝒮 V₀` that averages over the adelic span of `k`
  modulo its rational points; `D.slice x` is translation by `l x` followed by it.
* `New.Space.Splitting.levi`: the homomorphism sending `(m, g₀)` to the element that acts by `m` on
  the frame `k`, by `g₀` on `V₀` and by `m*⁻¹` on the frame `l`.
* `New.pairWeil W V a b`: the Weil representation of the two unitary groups on `𝒮 (W.hom V)`,
  twisted by the automorphic characters `a` and `b` of the determinants.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## Coordinates on the radical and Levi factor of a line stabiliser

For a splitting `D : V'.Splitting V Unit` of `V'` into a hyperbolic plane and `V`, coordinates on
the stabiliser of the isotropic line: `New.Exchange.lineRadical` on the unipotent radical and
`New.Exchange.lineLevi` on the Levi factor.
-/

section LineParabolic

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {V' : Space E m t} {V : Space E n s}
  (D : V'.Splitting V Unit)

/-- The element `D.radicalElement c b` of the unipotent radical with `c = V.x⁻¹ * q.1` and
`b = 2 q.2`. -/
abbrev lineRadical (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) : G E t :=
  D.radicalElement (V.x⁻¹.val * q.1) (toAdele (2 : E) • q.2)

/-- The homomorphism that sends an idele `a` and an element `g` of the group of `V` to the Levi
element `D.levi (a⁻¹, g)`, which acts by `a⁻¹` on the isotropic line. -/
def lineLevi : (𝔸 E)ˣ × G E s →* G E t :=
  D.levi.comp (((Matrix.GeneralLinearGroup.scalar Unit).comp invMonoidHom).prodMap (.id (G E s)))

end LineParabolic

/-!
## Terms along a line in two models and Poisson's formula

Let `A` split `W'` as a hyperbolic plane plus `W`, and `X` split `V'` as a hyperbolic plane plus `V`
(`New.Space.Splitting`: isotropic dual frames `k`, `l` and an isometry `i`; `kAdelic`, `lAdelic`,
`iAdelic` are these in adelic coordinates, `kCoord`, `lCoord`, `iCoord` the forms that give the
three coordinates of a vector).
-/

section TwoLineTerms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Function _root_.Function

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

section

omit [WeilData E]

/-- The block on `W` of the Levi element of `A` attached to an invertible `m` and a unitary `g`
is `g`. -/
lemma iCoord_levi_iAdelic (m : GL Unit (𝔸 E)) (g : G E s) :
    A.iCoord * ((A.levi (m, g)).adeleMatrix * A.iAdelic) = g.adeleMatrix := by
  simp [Splitting.levi, Matrix.mul_assoc, G.adeleMatrix_ofMatrix, Matrix.add_mul, coord_mul_frame,
    coord_mul_frame_mul]

/-- The Levi element of `A` acting by the scalar `u` on its line, on the right, and the inverse of
`lineLevi X (c, h)`, on the left, scale the rank-one map `X.kAdelic * A.kCoord` by `c * u`. -/
lemma lineLevi_inv_mul_kAdelic_mul_levi (u c : (𝔸 E)ˣ) (g : G E s) (h : G E t) :
    (lineLevi X (c, h))⁻¹.adeleMatrix *
        (X.kAdelic * (A.kCoord * (A.levi (GeneralLinearGroup.scalar Unit u, g)).adeleMatrix)) =
      (↑(c * u) : 𝔸 E) • (X.kAdelic * A.kCoord) := by
  simp [lineLevi, Splitting.levi, G.adeleMatrix_inv, G.adeleMatrix_ofMatrix, conjTranspose_coord,
    Pi.star_def, ← smul_eq_diagonal_mul, smul_smul, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, stdForm_mul_stdForm_mul, coord_mul_frame_mul, mul_comm]

end

/-- In each model, the adelic frame `l` of the plane, embedded in `Hom(W', V')` by `planeSplitting`,
is the Kronecker product of the frames of the two lines that translate in `lineTerm`. -/
lemma planeSplitting_iAdelic_mul_planeModel_lAdelic (β : Bool) :
    (planeSplitting A X).iAdelic * (planeModel W V β).lAdelic =
      cond β (X.kAdelic ⊗ₖ A.kCoordᵀ) (X.lAdelic ⊗ₖ A.lCoordᵀ) := by
  cases β <;> simp [planeModel, planeSplitting, removePlanes, Splitting.symm, kAdelic, lAdelic,
    iAdelic, kCoord, lCoord, Space.map_J, hom_point_inv_mul_kronecker, conjTranspose_map_toAdele,
    Matrix.mul_assoc, ratMap_mul_toAdele, fromCols_mul_fromRows, -coe_units_inv, -transpose_mul]

end TwoLineTerms

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ShortIsotropicVectors
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.matrixToVec_vecToMatrix _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.vecToMatrix_matrixToVec
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Short isotropic vectors and means of theta functionals over isotropic subspaces

This file prepares the rapid decay of theta kernels under a support condition on Ψ, on the data
space of Hom(S, T), which carries the representation `New.pairWeil`. The datum v ⊗ Ψ ⊗ f₀ is
`integrated _ v (schrodingerOp _ P Ψ f₀)`, with v in Fock space, Ψ Schwartz–Bruhat above a set P
of finite places disjoint from its conjugate (`New.IsSchwartzBruhat`), and f₀ in the finite part
`New.Space.finitePart`. The argument is the one for cusp forms. At a point of large height the
lattice has a short isotropic vector, and θ is invariant under the rational maps of rank one
through it. The mean over the adelic maps of this kind vanishes by the support condition on Ψ
(`New.map_schrodingerOp_eq_zero_of_invariant`), and θ is close to this mean because the maps are
short (`New.Space.exists_norm_sub_subspaceMean_le`).

## Main definitions and results

* `New.Space.exists_short_isotropic`: If the height of `g` exceeds `2`, then the lattice of `S` at
  `g` contains a nonzero isotropic vector, written as a matrix with one column, of length at most
  `2 / height g` (`latticeBall`).
* `New.Space.exists_norm_sub_subspaceMean_le`: for vectors `z i` of the lattice at `g` of lengths
  at most `δ` spanning an isotropic subspace `Z`, a bounded functional invariant under the
  Heisenberg operators of `Z` is close, on data with finite part `f₀`, to its mean
  `New.Space.subspaceMean` over the adelic points of `Z` modulo the rational ones.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

namespace New

section KernelDecay

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.New.Heisenberg _root_.ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

/-! ### Rational matrices in adelic coordinates, short vectors -/

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Supports -/

/-- Let `Ψ` be Schwartz–Bruhat above a set `P` of finite places disjoint from its conjugate, `I` a
submodule of the adelic vectors of `V`, and `A` a bounded linear map on `𝒮 V` that is invariant
under the Heisenberg operators `ϱ z` for `z` in `I`. If no `y` with `Ψ y ≠ 0` is orthogonal to the
finite part of `I`, then `A` kills `Ψ ⊗ f` (`schrodingerOp`). -/
theorem Space.map_eq_zero_of_support_not_orthogonal {E n X : Type*} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [NormedAddCommGroup X] [NormedSpace ℂ X] {s : n → ℤˣ}
    {V : Space E n s} {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ] (I : Submodule (𝔸 E) (n → 𝔸 E))
    {A : 𝒮 V →L[ℂ] X} (hA : ∀ z ∈ I, ∀ f : 𝒮 V, A (V.ϱ z f) = A f)
    (h_supp : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ z ∈ I, star (fun k : n ↦ (z k).2) ⬝ᵥ y ≠ 0)
    (f : 𝒮 V) : A (V.schrodingerOp P Ψ f) = 0 := by
  classical
  -- It is enough to kill the indicators of small cosets near a point `y` of the support. Some
  -- `ϱ z`, with `z` in `I` above the conjugate of `P`, multiplies them by a constant other than
  -- `1`, while `A` is invariant under it.
  refine hΨ.mem_of_cosets ((A ∘L .apply ℂ _ f).ker.comap (V.schrodingerOp P)) fun y hy ↦ ?_
  obtain ⟨z, hz, h_ne⟩ := h_supp y hy
  let u (k : n) : 𝔸f E := (z k).2
  -- By self-duality of `Ô E`, the character is not trivial on the multiples of `u* y`.
  let χ (c : 𝔸f E) (x : n → 𝔸f E) : ℂ := stdLattice.selfDualAddChar E (star (c • u) ⬝ᵥ x)
  obtain ⟨c, hc⟩ : ∃ c : 𝔸f E, χ c y ≠ 1 := by
    by_contra! h_one
    refine h_ne <| eq_zero_of_forall_mul_integral fun a ↦
      (stdLattice.forall_selfDualAddChar_mul_eq_one_iff _).1 fun b _ ↦ ?_
    simpa [χ, mul_right_comm] using h_one (star (a * b))
  -- The part of `c • u` above the conjugate of `P` comes from a multiple of `z`.
  have h_inv (F : 𝒮 V) : A (V.ϱ (finVec (idem P.conjClosure • star (idem P) • c • u)) F) = A F := by
    let a : 𝔸 E := (0, α.val * idem P.conjClosure * star (idem P) * c)
    have h_vec : finVec (idem P.conjClosure • star (idem P) • c • u) = a • z := by
      ext1 k
      ext1 <;> simp [a, u, finVec, mul_assoc]
    rw [h_vec, hA _ (I.smul_mem a hz)]
  -- The neighbourhood of `y` is where the locally constant multiplier keeps its value.
  refine ⟨{x : n → 𝔸f E | χ c x = χ c y},
    (isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)).eventually_eq y,
      fun t w _ h_coset ↦ ?_⟩
  have h_const : (fun x : n → 𝔸f E ↦ χ c (idem P • x) * cosetIndicator P t w x) =
      χ c y • cosetIndicator P t w :=
    funext fun x ↦ mul_eq_mul_right_iff.2 (or_not.imp (h_coset x) fun hx ↦ ite_eq_right hx)
  -- That operator multiplies the function in `schrodingerOp` by the character above.
  let F : 𝒮 V := V.schrodingerOp P (cosetIndicator P t w) f
  have h_eigen : χ c y • A F = A F := by
    nth_rw 2 [← h_inv]
    rw [rho_schrodingerOp hP, IsSchwartzBruhat.schrodingerAct_star_idem_smul hP, h_const]
    simp [F]
  have h_sub : (χ c y - 1) • A F = 0 := by rw [sub_smul, h_eigen, one_smul, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 hc)).1 h_sub

section Supports

variable {S : Space E n s} {T : Space E n' s'}

/-- The matrix of the map `z ↦ X z Yᴴ ε` on matrices written as vectors, where `ε` is the standard
form of signs `s`. -/
noncomputable abbrev shiftMatrix (s : n → ℤˣ) (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) :
    Matrix (n' × n) (p × q) (𝔸 E) :=
  X ⊗ₖ (Yᴴ * stdForm E s)ᵀ

/-- Let `Ψ` be Schwartz–Bruhat above a set `P` of finite places disjoint from its conjugate. Let
`ℓ` be a bounded functional on the data space of Hom(S, T) that is invariant under the Heisenberg
operators `ϱ (X z Yᴴ ε)` for all adelic `z` (`shiftMatrix`; `ε` is the standard form). If the finite
part of `Xᴴ y Y` is not zero for every `y` with `Ψ y ≠ 0`, then `ℓ` kills `Ψ ⊗ f`
(`schrodingerOp`). -/
lemma map_schrodingerOp_eq_zero_of_invariant {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ]
    (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (z : p × q → 𝔸 E) (f : 𝒮 (S.hom T)), ℓ (ϱ (S.hom T) (shiftMatrix s X Y *ᵥ z) f) = ℓ f)
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → (X.map snd)ᴴ * (vecToMatrix y * Y.map snd) ≠ 0)
    (f : 𝒮 (S.hom T)) : ℓ (schrodingerOp (S.hom T) P Ψ f) = 0 := by
  classical
  -- The entries of `Xᴴ y Y` are the pairings of `y` with the columns of `shiftMatrix s X Y`.
  refine map_eq_zero_of_support_not_orthogonal hP (LinearMap.range (shiftMatrix s X Y).mulVecLin)
    (Set.forall_mem_range.2 hℓ) (fun y hy ↦ ?_) f
  let K (i : p) (j : q) (x : n' × n) : 𝔸f E := (X x.1 i * star (Y x.2 j)).2
  obtain ⟨i, j, h_ne⟩ : ∃ (i : p) (j : q), star (K i j) ⬝ᵥ y ≠ 0 := by
    simpa [← ext_iff, K, dotProduct, Fintype.sum_prod_type, mul_apply, vecToMatrix,
      Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h_supp y hy
  have h_col : (fun x : n' × n ↦ ((shiftMatrix s X Y *ᵥ Pi.single (i, j) 1) x).2) = K i j :=
    funext fun x ↦ by simp [K, shiftMatrix, stdForm]
  exact ⟨shiftMatrix s X Y *ᵥ Pi.single (i, j) 1, ⟨Pi.single (i, j) 1, rfl⟩, by rwa [h_col]⟩

end Supports

/-! ### Short isotropic vectors -/

section AdelicPoints

variable {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype ι] {s : n → ℤˣ}
  (V : Space E n s)

/-- The adelic points of a subspace `Z` of `V`: the span over the adeles of the adelic vectors of
the elements of `Z`. -/
noncomputable def Space.adelicPoints (Z : Submodule E (n → E)) : Submodule (𝔸 E) (n → 𝔸 E) :=
  Submodule.span (𝔸 E) (V.vecAtPoint '' Z)

/-- The rational points among the adelic points of a subspace `Z` of `V`: the adelic vectors of the
elements of `Z`. -/
noncomputable def Space.ratPoints (Z : Submodule E (n → E)) : AddSubgroup (V.adelicPoints Z) where
  carrier := {x : V.adelicPoints Z | ∃ γ ∈ Z, V.vecAtPoint γ = x}
  add_mem' := by
    rintro x y ⟨γ, hγ, hx⟩ ⟨η, hη, hy⟩
    exact ⟨γ + η, add_mem hγ hη, by simp [hx, hy]⟩
  zero_mem' := ⟨0, zero_mem Z, map_zero _⟩
  neg_mem' := by
    rintro x ⟨γ, hγ, hx⟩
    exact ⟨-γ, neg_mem hγ, by simp [hx]⟩

/-- The adelic points of the span of finitely many vectors `z i` are the adelic combinations of the
adelic vectors of the `z i`. -/
lemma Space.mem_adelicPoints_span_range_iff {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) (x : n → 𝔸 E) :
    x ∈ V.adelicPoints (Submodule.span E (Set.range z)) ↔
      ∃ c : ι → 𝔸 E, ∑ i : ι, c i • V.vecAtPoint (z i) = x := by
  let W : Submodule (𝔸 E) (n → 𝔸 E) := .span (𝔸 E) (Set.range fun i : ι ↦ V.vecAtPoint (z i))
  have h_le : Submodule.span E (Set.range z) ≤ W.comap V.vecAtPoint :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
  have h_span : V.adelicPoints (Submodule.span E (Set.range z)) = W := by
    refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 h_le)) (Submodule.span_mono ?_)
    exact Set.range_subset_iff.2 fun i ↦ ⟨z i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  rw [h_span, Submodule.mem_span_range_iff_exists_fun]

/-- There is `R > 0` such that, for every nonzero natural number `M`, every adele is congruent
modulo `E` to `M` times an adele with integral finite part and infinite components of modulus at
most `R`. -/
lemma exists_toAdele_add_eq_nsmul (E : Type) [Field E] [CMType E] :
    ∃ R : ℝ, 0 < R ∧ ∀ M : ℕ, M ≠ 0 → ∀ c : 𝔸 E,
      ∃ (a : E) (w : 𝔸 E), toAdele a + c = M • w ∧ ‖w.1‖ ≤ R ∧ w.2 ∈ Ô E := by
  -- `F` is a fundamental domain for `E` in its adeles, inside a ball of radius `R` times `Ô E`.
  obtain ⟨R, hR, -, F, h_box, -, -, h_fund⟩ := exists_hasFundDomain_toAdele (E := E)
  refine ⟨R, hR, fun M hM c ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : E, toAdele a + toAdele (M : E)⁻¹ * c ∈ F := (h_fund _).exists
  obtain ⟨h_ball, h_int⟩ := h_box ha
  refine ⟨M * a, toAdele a + toAdele (M : E)⁻¹ * c, ?_, mem_closedBall_zero_iff.1 h_ball, h_int⟩
  rw [nsmul_eq_mul, ← map_natCast (toAdele (E := E)), mul_add, ← mul_assoc, ← map_mul, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM), map_one, one_mul]

/-- The map `c ↦ ∑ c i • z i` from adelic coefficients to the adelic points of the span of the
vectors `z i`. -/
noncomputable def Space.adelicCombination (z : ι → n → E) :
    (ι → 𝔸 E) →+ V.adelicPoints (Submodule.span E (Set.range z)) :=
  .mk' (fun c : ι → 𝔸 E ↦ ⟨∑ i : ι, c i • V.vecAtPoint (z i),
      (V.mem_adelicPoints_span_range_iff z _).2 ⟨c, rfl⟩⟩)
    fun c c' ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])

lemma Space.continuous_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Continuous (V.adelicCombination z) :=
  Continuous.subtype_mk (by fun_prop) _

/-- Every adelic point of the span of the `z i` is an adelic combination of the `z i`. -/
lemma Space.adelicCombination_surjective {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Function.Surjective (V.adelicCombination z) := by
  intro x
  obtain ⟨c, hc⟩ := (V.mem_adelicPoints_span_range_iff z x).1 x.prop
  exact ⟨c, Subtype.ext hc⟩

/-- The map `c ↦ ∑ c i • z i` carries rational coefficients to rational points of the span. -/
lemma Space.ratVectors_le_comap_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    New.ratVectors E ι ≤
      (V.ratPoints (Submodule.span E (Set.range z))).comap (V.adelicCombination z) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨∑ i : ι, a i • z i, (Submodule.mem_span_range_iff_exists_fun E).2 ⟨a, rfl⟩, ?_⟩
  simp [adelicCombination, LinearMap.map_smulₛₗ]

/-- The adelic points of a subspace `Z` of `V` modulo the rational ones form a compact group. -/
lemma Space.compactSpace_adelicPoints_quotient {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (Z : Submodule E (n → E)) :
    CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := by
  -- For generators `z i` of `Z`, the map `c ↦ ∑ c i • z i` makes it a quotient of `𝔸 ^ m ⧸ E ^ m`.
  obtain ⟨m, z, rfl⟩ : ∃ (m : ℕ) (z : Fin m → n → E), Submodule.span E (Set.range z) = Z :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian Z)
  let Z : Submodule E (n → E) := Submodule.span E (Set.range z)
  let ψ : (Fin m → 𝔸 E) ⧸ New.ratVectors E (Fin m) →+ V.adelicPoints Z ⧸ V.ratPoints Z :=
    QuotientAddGroup.map _ _ (V.adelicCombination z) (V.ratVectors_le_comap_adelicCombination z)
  have hψ_onto : Function.Surjective ψ :=
    (QuotientAddGroup.mk_surjective.comp (V.adelicCombination_surjective z)).of_comp
      (g := QuotientAddGroup.mk)
  exact hψ_onto.compactSpace <| QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1
    (QuotientAddGroup.continuous_mk.comp (V.continuous_adelicCombination z))

/-- The mean of a function `F` on adelic vectors over the adelic points of a subspace `Z` of `V`
modulo the rational ones, for the Haar probability measure of this compact group. It is meant for
`F` periodic under the rational points. -/
noncomputable def Space.subspaceMean (Z : Submodule E (n → E)) (F : (n → 𝔸 E) → ℂ) : ℂ :=
  haveI : CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := V.compactSpace_adelicPoints_quotient Z
  quotMean (V.ratPoints Z) fun x : V.adelicPoints Z ↦ F x

end AdelicPoints

section IsotropicShifts

/-- On the adelic points of an isotropic subspace `Z` of `V`, the Heisenberg operators compose
without a cocycle. -/
lemma Space.rho_add_of_mem_adelicPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {x y : n → 𝔸 E}
    (hx : x ∈ V.adelicPoints Z) (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) :
    V.ϱ (x + y) f = V.ϱ x (V.ϱ y f) := by
  -- The form vanishes on rational points, hence by sesquilinearity on their adelic span.
  have h_form : star y ⬝ᵥ stdForm E s *ᵥ x = 0 := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx hy =>
      obtain ⟨η, hη, rfl⟩ := hx
      obtain ⟨γ, hγ, rfl⟩ := hy
      rw [V.stdForm_vecAtPoint, h_iso γ hγ η hη, map_zero]
    | _ => simp [mulVec_add, mulVec_smul, *]
  have h_beta : (adelicHeisenberg E s).β x y = 1 := by simp [adelicHeisenberg, h_form]
  rw [V.heisenbergRep.mul, h_beta, one_smul]

/-- Let `Z` be an isotropic subspace of `V` and `Λ` a bounded functional that is invariant under the
Heisenberg operators of `Z`. Then `x ↦ Λ (ϱ x f)` is continuous on the adelic points of `Z` and
periodic under the rational ones. -/
lemma Space.isContPeriodic_ratPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) (f : 𝒮 V) :
    IsContPeriodic (V.ratPoints Z) fun x : V.adelicPoints Z ↦ Λ (V.ϱ x f) := by
  refine ⟨by fun_prop, ?_⟩
  rintro y ⟨γ, hγ, hy⟩ x
  simp only [Submodule.coe_add, rho_add_of_mem_adelicPoints h_iso y.prop x.prop]
  rw [← hy, h_inv γ hγ]

/-- Let `V` be a hermitian space over the CM field `E` with Weil data. Let `Z` be a subspace of
`E^n` that is isotropic for the form `J` of `V`. Let `Λ` be a bounded (continuous linear) functional
on the Schwartz space `𝒮 V` with `Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f` for every rational vector
`γ ∈ Z`, where `V.ϱ x` is the Heisenberg operator of the adelic vector `x`. Then the mean
(`V.subspaceMean Z`) of `x ↦ Λ (V.ϱ x f)` over the adelic points of `Z` modulo the rational ones is,
as a function of `f`, again a bounded functional `Λ₀` on `𝒮 V`. -/
lemma Space.exists_eq_subspaceMean {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) :
    ∃ Λ₀ : 𝒮 V →L[ℂ] ℂ, ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f) := by
  have := V.compactSpace_adelicPoints_quotient Z
  let A (q : V.adelicPoints Z ⧸ V.ratPoints Z) : 𝒮 V →L[ℂ] ℂ := Λ ∘L V.ϱ (q.out : V.adelicPoints Z)
  exact ⟨strongIntegral (Measure.addHaarMeasure ⊤) A, strongIntegral_apply _ A
    fun f ↦ (isContPeriodic_ratPoints h_iso h_inv f).integrable_out⟩

/-- Let `Z` be an isotropic subspace of `V`, `Λ` a bounded functional that is invariant under the
Heisenberg operators of `Z`, and `Λ₀` the mean of `Λ ∘ ϱ x` over the adelic points `x` of `Z` modulo
the rational ones. Then `Λ₀` is invariant under `ϱ y` for all adelic points `y` of `Z`. -/
lemma Space.subspaceMean_rho {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ Λ₀ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f)
    (h_mean : ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f))
    {y : n → 𝔸 E} (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) : Λ₀ (V.ϱ y f) = Λ₀ f := by
  have := V.compactSpace_adelicPoints_quotient Z
  have h_shift (x : V.adelicPoints Z) : V.ϱ x (V.ϱ y f) = V.ϱ (x + y) f :=
    (rho_add_of_mem_adelicPoints h_iso x.prop hy f).symm
  simp only [h_mean, subspaceMean, h_shift]
  exact quotMean_translate (isContPeriodic_ratPoints h_iso h_inv f) ⟨y, hy⟩

/-- Let `f₀` lie in the finite part of `𝒮 V`. There is a nonzero natural number `M` such that, for
every adelic vector `u` with integral finite part, the Heisenberg operator of the finite part of
`M • u` fixes `f₀`. -/
lemma Space.exists_rho_nsmul_eq_self {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V}
    (hf₀ : f₀ ∈ V.finitePart) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ u : n → 𝔸 E, (∀ k : n, (u k).2 ∈ Ô E) →
      V.ϱ (fun k : n ↦ (0, ((M • u) k).2)) f₀ = f₀ := by
  -- The map `x ↦ ϱ (finVec x) f₀` is locally constant, and `finVec` multiplies by `α`; some `M`
  -- carries the compact set `α⁻¹ Ô ^ n` into the neighbourhood of `0` where it is constant.
  obtain ⟨M, hM, h_near⟩ : ∃ M : ℕ, M ≠ 0 ∧
      ∀ x ∈ (fun x : n → 𝔸f E ↦ (α (E := E))⁻¹.val • x) '' stdLattice E n,
        V.ϱ (finVec ((M : 𝔸f E) • x)) f₀ = V.ϱ (finVec 0) f₀ :=
    exists_natCast_smul_mem_of_isCompact E
      (stdLattice.isCompact_stdLattice.image (continuous_const_smul _))
      ((V.isLocallyConstant_rho_finVec hf₀).eventually_eq 0)
  refine ⟨M, hM, fun u hu ↦ ?_⟩
  have h_vec : (fun k : n ↦ (0, ((M • u) k).2)) =
      finVec ((M : 𝔸f E) • (α (E := E))⁻¹.val • fun k : n ↦ (u k).2) :=
    funext fun k ↦ by simp [finVec, mul_left_comm (α (E := E)).val]
  have h_zero : finVec (0 : n → 𝔸f E) = 0 := funext fun k ↦ by simp [finVec]
  rw [h_vec, h_near _ ⟨fun k ↦ (u k).2, hu, rfl⟩, h_zero, Rep.rho_zero_apply]

/-- Let `f₀` lie in the finite part of `𝒮 V` and let `ι` be a finite index type. There is `C` as
follows. Let the vectors `z i` lie in the lattice at `g` with lengths at most `δ ≥ 0`
(`latticeBall`). Then every adelic point `x` of their span has a rational translate `γ + x` such
that `ϱ (g⁻¹ (γ + x))` acts on the data `v ⊗ f₀` (`integrated`) as a real translation of `v`
(`realHeisenbergOp`) by a vector whose coordinates have modulus at most `C δ`. -/
lemma Space.exists_rho_eq_realHeisenbergOp {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G E s) (δ : ℝ) (z : ι → n → E), 0 ≤ δ →
      (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      ∀ x ∈ V.adelicPoints (Submodule.span E (Set.range z)),
      ∃ γ ∈ Submodule.span E (Set.range z), ∃ y : NumberField.InfinitePlace E × n → ℂ,
        ‖y‖ ≤ C * δ ∧
        ∀ v : fockSpace (realSigns E s),
          V.ϱ (g⁻¹.adeleMatrix *ᵥ (V.vecAtPoint γ + x)) (V.integrated v f₀) =
            V.integrated (realHeisenbergOp y v) f₀ := by
  obtain ⟨M, hM, h_fix⟩ : ∃ M : ℕ, M ≠ 0 ∧ ∀ u : n → 𝔸 E, (∀ k : n, (u k).2 ∈ Ô E) →
      V.ϱ (fun k : n ↦ (0, ((M • u) k).2)) f₀ = f₀ := exists_rho_nsmul_eq_self hf₀
  obtain ⟨R, hR, h_reduce⟩ := exists_toAdele_add_eq_nsmul E
  let σ : NumberField.InfinitePlace E → ℂ := fst (scaleIdele E).val
  refine ⟨M * Fintype.card ι * R * ‖σ⁻¹‖, by positivity, fun g δ z hδ hz x hx ↦ ?_⟩
  -- Write `x = ∑ c i • z i` and reduce the coefficients modulo `E` to `M • w i`.
  obtain ⟨c, rfl⟩ := (V.mem_adelicPoints_span_range_iff z x).1 hx
  have h_coeff (i : ι) :
      ∃ (a : E) (w : 𝔸 E), toAdele a + c i = M • w ∧ ‖w.1‖ ≤ R ∧ w.2 ∈ Ô E := h_reduce M hM (c i)
  choose a w h_eq hw_le hw_int using h_coeff
  obtain ⟨hz_int, hz_le⟩ : (∀ i : ι, z i ∈ (V.move g).baseLattice) ∧
      ∀ i : ι, ‖(V.move g).archCoords (z i)‖ ≤ δ := forall_and.1 hz
  let u : n → 𝔸 E := ∑ i : ι, w i • (V.move g).vecAtPoint (z i)
  have h_point : g⁻¹.adeleMatrix *ᵥ (V.vecAtPoint (∑ i : ι, a i • z i) +
      ∑ i : ι, c i • V.vecAtPoint (z i)) = M • u := by
    simp only [u, map_sum, LinearMap.map_smulₛₗ, ← Finset.sum_add_distrib, ← add_smul, h_eq,
      vecAtPoint_move, mulVec_sum, mulVec_smul, Finset.smul_sum, smul_assoc]
  have hu_int (k : n) : (u k).2 ∈ Ô E := by
    simp only [u, Finset.sum_apply, Prod.snd_sum]
    exact sum_mem fun i _ ↦ mul_mem (hw_int i) (hz_int i k)
  have hu_le (τ : NumberField.InfinitePlace E) (k : n) :
      ‖(u k).1 τ‖ ≤ Fintype.card ι * (R * δ) := by
    have h_term (i : ι) : ‖(w i).1 τ * ((V.move g).vecAtPoint (z i) k).1 τ‖ ≤ R * δ := by
      have h_coord : ‖((V.move g).vecAtPoint (z i) k).1 τ‖ ≤ ‖(V.move g).archCoords (z i)‖ :=
        PiLp.norm_apply_le ((V.move g).archCoords (z i)) (τ, k)
      grw [norm_mul, norm_le_pi_norm (w i).1 τ, hw_le i, h_coord, hz_le i]
    simpa [u, Finset.sum_apply, Prod.fst_sum] using
      norm_sum_le_of_le Finset.univ fun i _ ↦ h_term i
  have h_size : ‖realCoord (M • u)‖ ≤ M * Fintype.card ι * R * ‖σ⁻¹‖ * δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨τ, k⟩ ↦ ?_
    calc ‖realCoord (M • u) (τ, k)‖
      _ = M * ‖(u k).1 τ‖ * ‖σ⁻¹ τ‖ := by simp [σ, realCoord, div_eq_mul_inv]
      _ ≤ M * (Fintype.card ι * (R * δ)) * ‖σ⁻¹‖ := by grw [hu_le τ k, norm_le_pi_norm σ⁻¹ τ]
      _ = _ := by ring
  refine ⟨∑ i : ι, a i • z i, (Submodule.mem_span_range_iff_exists_fun E).2 ⟨a, rfl⟩,
    realCoord (M • u), h_size, fun v ↦ ?_⟩
  rw [h_point, rho_integrated_realCoord, h_fix u hu_int]

/-- The Heisenberg operator of `x` passes through the Weil operator `ω g` as that of `g⁻¹ x`. -/
lemma Space.rho_omega {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x : n → 𝔸 E) (f : 𝒮 V) :
    V.ϱ x (V.ω g f) = V.ω g (V.ϱ (g⁻¹.adeleMatrix *ᵥ x) f) := by
  rw [omega_rho, mulVec_mulVec, ← adeleMatrix_mul, mul_inv_cancel, adeleMatrix_one, one_mulVec]

/-- Differencing along short isotropic vectors. Let `f₀` lie in the finite part of `𝒮 V`, let `l` be
a natural number and `ι` a finite index type. There is `C` as follows. Let the vectors `z i` of the
lattice at `g` have lengths at most `δ ≥ 0` and span an isotropic subspace `Z`. Let `Λ` be a bounded
functional that is invariant under the Heisenberg operators `ϱ` of `Z`. Suppose that, for all `f`,
a bound for the differences `‖Λ (ω g f) - Λ (ϱ x (ω g f))‖` at all adelic points `x` of `Z` bounds
`‖Λ (ω g f)‖`. Then `‖Λ (ω g (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω g‖ δ ^ l ‖v‖_l` for all `v` whose moment `‖v‖_l`
(`fockMoment`) is finite. Here `v ⊗ f₀` is `V.integrated v f₀`. -/
lemma Space.exists_norm_le_of_differences {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ (f : 𝒮 V) (B : ℝ),
        (∀ x ∈ V.adelicPoints Z, ‖Λ (V.ω g f) - Λ (V.ϱ x (V.ω g f))‖ ≤ B) → ‖Λ (V.ω g f)‖ ≤ B) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖Λ (V.ω g (V.integrated v f₀))‖ ≤ C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by
  -- Modulo `Z`, the shifts `ϱ (g⁻¹ x)` act on `v ⊗ f₀` by real translations of size at most `C₀ δ`.
  -- On Fock space each derivative along them gains this factor and costs one moment of `v`.
  obtain ⟨C, h_fock⟩ := exists_enorm_le_mul_fockMoment_of_norm_sub_le (ε := realSigns E s) l
  obtain ⟨C₀, hC₀, h_real⟩ := exists_rho_eq_realHeisenbergOp hf₀ ι
  let J : fockSpace (realSigns E s) →L[ℂ] 𝒮 V := V.integrated.flip f₀
  refine ⟨C * ‖J‖ * C₀ ^ l, by positivity, ?_⟩
  rintro g δ z _ Λ hδ hz rfl h_iso h_inv h_shifts v hv
  let L : 𝒮 V →L[ℂ] ℂ := Λ ∘L V.ω g
  have h_diff (v : fockSpace (realSigns E s)) (B : ℝ)
      (hB : ∀ y : NumberField.InfinitePlace E × n → ℂ, ‖y‖ ≤ C₀ * δ →
        ‖(L ∘L J) v - (L ∘L J) (realHeisenbergOp y v)‖ ≤ B) :
      ‖(L ∘L J) v‖ ≤ B := by
    refine h_shifts (J v) B fun x hx ↦ ?_
    obtain ⟨γ, hγ, y, hy, h_eq⟩ := h_real g δ z hδ hz x hx
    have h_value : Λ (V.ϱ x (V.ω g (J v))) = (L ∘L J) (realHeisenbergOp y v) := by
      change Λ (V.ϱ x (V.ω g (V.integrated v f₀))) =
        Λ (V.ω g (V.integrated (realHeisenbergOp y v) f₀))
      rw [← h_eq, ← rho_omega,
        rho_add_of_mem_adelicPoints h_iso (Submodule.subset_span ⟨γ, hγ, rfl⟩) hx, h_inv γ hγ]
    rw [h_value]
    exact hB y hy
  have h_enorm : ‖(L ∘L J) v‖ₑ ≤ ENNReal.ofReal (C * ‖L ∘L J‖ * (C₀ * δ) ^ l) * fockMoment l v :=
    h_fock _ (L ∘L J) (by positivity) fun _ ↦ h_diff
  calc ‖(L ∘L J) v‖
    _ ≤ C * ‖L ∘L J‖ * (C₀ * δ) ^ l * (fockMoment l v).toReal := by
      rw [← toReal_enorm, ← toReal_ofReal_mul _ _ (by positivity)]
      exact toReal_mono (mul_ne_top ofReal_ne_top hv) h_enorm
    _ ≤ C * (‖L‖ * ‖J‖) * (C₀ * δ) ^ l * (fockMoment l v).toReal := by grw [L.opNorm_comp_le]
    _ = _ := by ring

/-- Let `f₀` lie in the finite part of `𝒮 V`, let `l` be a natural number and `ι` a finite index
type. There is `C` as follows. Let `g` be an adelic point of the unitary group, `δ ≥ 0`, and let the
vectors `z i` of the lattice at `g` have lengths at most `δ` (`latticeBall`) and span an isotropic
subspace `Z` of `V`. Let `Λ` be a bounded functional on `𝒮 V` that is invariant under the Heisenberg
operators `ϱ` of `Z`, and `Λ₀` the mean of `Λ ∘ ϱ x` over the adelic points `x` of `Z` modulo the
rational ones (it exists by `exists_eq_subspaceMean`). Then `‖(Λ - Λ₀) (ω g (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω g‖
δ ^ l ‖v‖_l` for all `v` in Fock space whose moment `‖v‖_l` (`fockMoment`) is finite. Here `ω` is
the Weil representation and `v ⊗ f₀` is `V.integrated v f₀`. -/
theorem Space.exists_norm_sub_subspaceMean_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ Λ₀ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f)) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖(Λ - Λ₀) (V.ω g (V.integrated v f₀))‖ ≤
        C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by
  -- The functional `Λ - Λ₀` has mean zero, so it is the mean of its differences, and
  -- `‖(Λ - Λ₀) ∘ ω g‖ ≤ 2 ‖Λ ∘ ω g‖` because the operators `ϱ` preserve norms.
  obtain ⟨C, hC, h_differences⟩ := exists_norm_le_of_differences hf₀ l ι
  refine ⟨2 * C, by positivity, fun g δ z Z Λ Λ₀ hδ hz hZ h_iso h_inv h_mean v hv ↦ ?_⟩
  have := V.compactSpace_adelicPoints_quotient Z
  have h_norm_mean : ‖Λ₀ ∘L V.ω g‖ ≤ ‖Λ ∘L V.ω g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h_term (x : V.adelicPoints Z) : ‖Λ (V.ϱ x (V.ω g f))‖ ≤ ‖Λ ∘L V.ω g‖ * ‖f‖ := by
      rw [rho_omega, ← V.heisenbergRep.norm_map (g⁻¹.adeleMatrix *ᵥ x) f]
      exact (Λ ∘L V.ω g).le_opNorm _
    rw [ContinuousLinearMap.comp_apply, h_mean]
    exact norm_quotMean_le _ h_term
  have h_norm : ‖(Λ - Λ₀) ∘L V.ω g‖ ≤ 2 * ‖Λ ∘L V.ω g‖ := by
    grw [ContinuousLinearMap.sub_comp, norm_sub_le, h_norm_mean, two_mul]
  have h_mean_inv {x : n → 𝔸 E} (hx : x ∈ V.adelicPoints Z) (f : 𝒮 V) : Λ₀ (V.ϱ x f) = Λ₀ f :=
    subspaceMean_rho h_iso h_inv h_mean hx f
  have h_inv_sub (γ : n → E) (hγ : γ ∈ Z) (f : 𝒮 V) :
      (Λ - Λ₀) (V.ϱ (V.vecAtPoint γ) f) = (Λ - Λ₀) f := by
    simp only [_root_.sub_apply, h_inv γ hγ, h_mean_inv (Submodule.subset_span ⟨γ, hγ, rfl⟩)]
  have h_as_mean (f : 𝒮 V) : (Λ - Λ₀) f = quotMean (V.ratPoints Z)
      fun x : V.adelicPoints Z ↦ (Λ - Λ₀) f - (Λ - Λ₀) (V.ϱ x f) := by
    simp only [_root_.sub_apply, h_mean_inv (Submodule.coe_mem _), sub_sub_sub_cancel_right]
    rw [h_mean, subspaceMean, quotMean, quotMean,
      integral_sub (integrable_const _) (isContPeriodic_ratPoints h_iso h_inv f).integrable_out]
    simp
  have h_shifts (f : 𝒮 V) (B : ℝ) (hB : ∀ x ∈ V.adelicPoints Z,
      ‖(Λ - Λ₀) (V.ω g f) - (Λ - Λ₀) (V.ϱ x (V.ω g f))‖ ≤ B) : ‖(Λ - Λ₀) (V.ω g f)‖ ≤ B := by
    rw [h_as_mean]
    exact norm_quotMean_le _ fun x ↦ hB x (Submodule.coe_mem x)
  calc ‖(Λ - Λ₀) (V.ω g (V.integrated v f₀))‖
    _ ≤ C * ‖(Λ - Λ₀) ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal :=
      h_differences g δ z Z (Λ - Λ₀) hδ hz hZ h_iso h_inv_sub h_shifts v hv
    _ ≤ C * (2 * ‖Λ ∘L V.ω g‖) * δ ^ l * (fockMoment l v).toReal := by gcongr
    _ = _ := by ring

end IsotropicShifts

end KernelDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rapid decay of theta kernels of unitary dual pairs under support conditions

This file proves that the theta kernel `New.pairTheta` of the dual pair U(S) × U(T), acting on
data on Hom(S, T) through `New.pairWeil`, decays rapidly under support conditions on the finite
datum `Ψ`. The kernel is `(g, h) ↦ θ (ω (g, h) φ)`, with `g` in the adelic group of `S` and `h` in
that of `T`. At a point of large height the proof uses short pairs of rational matrices
(`New.IsShortPair`) and the rational maps of rank one `dᵢ ⟨cⱼ, ·⟩` that they span.
`New.modDatum S T 𝔪 Ψ v` is the datum `v ⊗ Ψ ⊗ vac` on `Hom(S, T)`, where `Ψ` is a function on
matrices modulo an ideal `𝔪` prime to its conjugate (`New.Modulus`), and `New.pairTheta` is its
theta kernel on `U(S) × U(T)`.

## Main definitions and results

* `New.pairTheta_decay_of_onto`: rapid decay of the theta kernel on U(T) when Ψ is supported on
  surjective maps.
* `New.pairTheta_decay_of_injective`: rapid decay of the theta kernel on U(S) when Ψ is supported on
  injective maps.
* `New.pairTheta_modDatum_decay`: suppose some place divides `𝔪` and `Ψ` is supported on left
  invertible matrices. Then the kernel decays rapidly in the height of `g`, with polynomial growth
  in the height of `h`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.
* `New.Modulus.liftFn`: A function Ψ of vectors modulo 𝔪 read on finite adelic vectors x: Ψ of the
  reduction of the components of x at the places dividing 𝔪 if these are integral, else 0.
* `New.Space.coordMatrix` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the coordinates
  `g⁻¹ x⁻¹ c` at an adelic point `g` of a matrix `c` over `E`.
* `New.Space.adelicPoints` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the span over the
  adeles of the adelic vectors of the elements of a subspace `Z` of `V`.

## Relation to the literature

Theta kernels of unitary dual pairs, with functoriality, seesaw, growth and rapid decay, are known.
Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, using small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1;
for decay, Kudla, Rallis, A regularized Siegel-Weil formula: the first term identity, Ann. Math. 140
(1994).
-/

noncomputable section

namespace New

section KernelDecay

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.New.Heisenberg _root_.ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Short pairs -/

/-- The matrix of the map `z ↦ d z cᴴ S.J` on matrices written as vectors. Its columns are the
rational maps `dᵢ ⟨cⱼ, ·⟩`, where `dᵢ` and `cⱼ` are the columns of `d` and `c` and `⟨·, ·⟩` is the
form of `S`. -/
noncomputable abbrev Space.rankOneMaps (S : Space E n s) (d : Matrix n' p E) (c : Matrix n q E) :
    Matrix (n' × n) (p × q) E :=
  d ⊗ₖ (cᴴ * S.J)ᵀ

/-- The conditions of the decay estimate at a point `(g, h)`, with `g` in the group of
`S : Space E n s` and `h` in that of `T : Space E n' s'`, on rational matrices `d` for `T` and `c`
for `S`, for a functional `ℓ` and a function `Ψ` on finite adelic maps. Below `d'` and `c'` are the
coordinates `Space.coordMatrix` of `d` at `h` and of `c` at `g`. -/
structure IsShortPair (g : G E s) (h : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ)
    (Ψ : (n' × n → 𝔸f E) → ℂ) (d : Matrix n' p E) (c : Matrix n q E) (x y t : ℝ) : Prop where
  /-- The columns of `d` are vectors of length at most `x` in the lattice at `h`. -/
  short_target : ∀ i : p, d.col i ∈ (T.move h).latticeBall x
  /-- The columns of `c` are vectors of length at most `y` in the lattice at `g`. -/
  short_source : ∀ j : q, c.col j ∈ (S.move g).latticeBall y
  /-- The product of the two length bounds is at most `t`. -/
  mul_le : x * y ≤ t
  /-- The columns of `d`, or those of `c`, span an isotropic subspace. -/
  isotropic : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0
  /-- `ℓ` is invariant under the Heisenberg operators of the rational maps `z cᴴ S.J`. -/
  invariant : ∀ (z : Matrix n' q E) (f : 𝒮 (S.hom T)),
    ℓ (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * cᴴ * S.J))) f) = ℓ f
  /-- Either the finite part of `d'ᴴ u c'` is not zero whenever `Ψ u ≠ 0`, or the mean of `ℓ ∘ ϱ u`
  over the adelic points `u` of the span of the maps `dᵢ ⟨cⱼ, ·⟩` is zero. -/
  ne_zero_or_mean_eq_zero :
    (∀ u : n' × n → 𝔸f E, Ψ u ≠ 0 →
      ((T.coordMatrix h d).map snd)ᴴ * (vecToMatrix u * (S.coordMatrix g c).map snd) ≠ 0) ∨
    ∀ f : 𝒮 (S.hom T),
      (S.hom T).subspaceMean (Submodule.span E (Set.range (S.rankOneMaps d c).col))
        (fun u : n' × n → 𝔸 E ↦ ℓ (ϱ (S.hom T) u f)) = 0

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]
  [Fintype p] [WeilData E] [Fintype q]

section ShortPair

variable {S : Space E n s} {T : Space E n' s'} {g : G E s} {h : G E s'} {d : Matrix n' p E}
  {c : Matrix n q E}

omit [WeilData E] [Fintype q] in
/-- The coordinates at `g` of a column of `c` form the column of `Space.coordMatrix`. -/
lemma Space.move_vecAtPoint_col (j : q) :
    (S.move g).vecAtPoint (c.col j) = (S.coordMatrix g c).col j :=
  S.vecAtPoint_move g (c.col j)

omit [WeilData E] in
/-- The adelic points of the span of the columns of `c` are the vectors `g c' w`, where `c'` is the
matrix of coordinates of `c` at `g` (`Space.coordMatrix`) and `w` is an adelic vector. -/
lemma Space.mem_adelicPoints_span_col_iff (g : G E s) (u : n → 𝔸 E) :
    u ∈ S.adelicPoints (Submodule.span E (Set.range c.col)) ↔
      ∃ w : q → 𝔸 E, g.adeleMatrix *ᵥ S.coordMatrix g c *ᵥ w = u := by
  have h_sum (w : q → 𝔸 E) :
      ∑ j : q, w j • S.vecAtPoint (c.col j) = g.adeleMatrix *ᵥ S.coordMatrix g c *ᵥ w := by
    have h_cancel : g.adeleMatrix * S.coordMatrix g c = S.x⁻¹.val * c.map toAdele := by
      rw [coordMatrix, ← Matrix.mul_assoc, ← adeleMatrix_mul, mul_inv_cancel, adeleMatrix_one,
        Matrix.one_mul]
    have h_col (j : q) : S.vecAtPoint (c.col j) = (S.x⁻¹.val * c.map toAdele).col j := rfl
    ext1 i
    rw [mulVec_mulVec, h_cancel]
    simp [h_col, mulVec, dotProduct, mul_comm]
  simp only [mem_adelicPoints_span_range_iff, h_sum]

omit [WeilData E] [Fintype p] [Fintype q] in
/-- At the point `(g, h)` the maps `dᵢ ⟨cⱼ, ·⟩` have the coordinates `d'ᵢ c'ⱼᴴ ε`, where `d'` and
`c'` are the coordinates of `d` at `h` and of `c` at `g`, and `ε` is the standard form. -/
lemma coordMatrix_rankOneMaps :
    (S.hom T).coordMatrix (onHom (g, h)) (S.rankOneMaps d c) =
      shiftMatrix s (T.coordMatrix h d) (S.coordMatrix g c) := by
  have h_form : g⁻¹.adeleMatrixᴴ * stdForm E s = stdForm E s * g.adeleMatrix :=
    calc g⁻¹.adeleMatrixᴴ * stdForm E s
      _ = g⁻¹.adeleMatrixᴴ * stdForm E s * (g⁻¹.adeleMatrix * g.adeleMatrix) := by
        rw [← adeleMatrix_mul, inv_mul_cancel, adeleMatrix_one, Matrix.mul_one]
      _ = stdForm E s * g.adeleMatrix := by
        rw [← Matrix.mul_assoc, conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix]
  have h_source : (cᴴ * S.J).map toAdele * S.x.val * g.adeleMatrix =
      (S.coordMatrix g c)ᴴ * stdForm E s := by
    simp [coordMatrix, S.map_J, h_form, Matrix.mul_assoc]
  have h_point : (S.hom T).x⁻¹.val = T.x⁻¹.val ⊗ₖ S.x.valᵀ := rfl
  have h_map : (S.rankOneMaps d c).map toAdele = d.map toAdele ⊗ₖ ((cᴴ * S.J).map toAdele)ᵀ :=
    Matrix.ext fun _ _ ↦ map_mul toAdele _ _
  rw [coordMatrix, ← map_inv, adeleMatrix_onHom, h_point, h_map, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul, Prod.fst_inv, inv_inv, h_source]
  rfl

omit [WeilData E] [Fintype p] [Fintype q] in
/-- If the columns `dᵢ` and `cⱼ` are vectors of lengths at most `x` and `y` in the lattices at `h`
and `g`, then the map `dᵢ ⟨cⱼ, ·⟩` has length at most `x y` and lies in the lattice of Hom(S, T) at
`(g, h)`. -/
lemma col_rankOneMaps_mem_latticeBall {i : p} {j : q} {x y : ℝ}
    (hd : d.col i ∈ (T.move h).latticeBall x) (hc : c.col j ∈ (S.move g).latticeBall y) :
    (S.rankOneMaps d c).col (i, j) ∈ ((S.hom T).move (onHom (g, h))).latticeBall (x * y) := by
  obtain ⟨hd_int, hd_le⟩ := hd
  obtain ⟨hc_int, hc_le⟩ := hc
  set u : n' → 𝔸 E := (T.move h).vecAtPoint (d.col i) with hu
  set w : n → 𝔸 E := (S.move g).vecAtPoint (c.col j) with hw
  have h_entry (k : n' × n) :
      ((S.hom T).move (onHom (g, h))).vecAtPoint ((S.rankOneMaps d c).col (i, j)) k =
        u k.1 * (star (w k.2) * stdForm E s k.2 k.2) := by
    simp only [hu, hw, move_vecAtPoint_col, coordMatrix_rankOneMaps]
    simp [stdForm]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [h_entry, stdForm] using mul_mem (hd_int k.1) (star_mem_Ô (hc_int k.2))
  -- At each infinite place the squared length of the map is the product of those of `u` and `w`,
  -- and that of `w` at one place is at most its total squared length.
  have h_place (τ : NumberField.InfinitePlace E) :
      ∑ k : n, ‖(w k).1 τ‖ ^ 2 ≤ ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun τ' : NumberField.InfinitePlace E ↦ ∑ k : n, ‖(w k).1 τ'‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ τ)
  refine le_of_sq_le_sq ?_ (mul_nonneg ((norm_nonneg _).trans hd_le) ((norm_nonneg _).trans hc_le))
  calc ‖((S.hom T).move (onHom (g, h))).archCoords ((S.rankOneMaps d c).col (i, j))‖ ^ 2
    _ = ∑ τ : NumberField.InfinitePlace E, ∑ k' : n',
        ‖(u k').1 τ‖ ^ 2 * ∑ k : n, ‖(w k).1 τ‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, archCoords, h_entry, stdForm,
        abs_unit_intCast, mul_pow, Finset.mul_sum]
    _ ≤ ∑ τ : NumberField.InfinitePlace E, ∑ k' : n',
        ‖(u k').1 τ‖ ^ 2 * ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by grw [h_place]
    _ = ‖(T.move h).archCoords (d.col i)‖ ^ 2 * ‖(S.move g).archCoords (c.col j)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq ((T.move h).archCoords _), Fintype.sum_prod_type,
        Finset.sum_mul]
      rfl
    _ ≤ (x * y) ^ 2 := by grw [hd_le, hc_le, mul_pow]

omit [WeilData E] in
/-- If the columns of `d`, or those of `c`, span an isotropic subspace, then the maps `dᵢ ⟨cⱼ, ·⟩`
span an isotropic subspace of Hom(S, T). -/
lemma isotropic_span_rankOneMaps (h_iso : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0) :
    ∀ γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
    ∀ η ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
      star γ ⬝ᵥ (S.hom T).J *ᵥ η = 0 := by
  have h_source : (cᴴ * S.J)ᵀᴴ * S.J⁻¹ᵀ * (cᴴ * S.J)ᵀ = (cᴴ * S.J * c)ᴴᵀ := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, ← transpose_mul,
      ← Matrix.mul_assoc, conjTranspose_mul (cᴴ * S.J),
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 S.isUnit_J)]
  have h_gram : (S.rankOneMaps d c)ᴴ * (S.hom T).J * S.rankOneMaps d c = 0 := by
    rw [hom_J, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h_source]
    rcases h_iso with h_zero | h_zero <;> simp [h_zero]
  rw [← range_mulVecLin]
  rintro _ ⟨γ, rfl⟩ _ ⟨η, rfl⟩
  simp only [mulVecLin_apply, star_mulVec_dotProduct, mulVec_mulVec, ← Matrix.mul_assoc, h_gram,
    zero_mulVec, dotProduct_zero]

end ShortPair

end KernelDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaIntegrals
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Terms of theta kernels at rational matrices and basic laws of theta integrals

This file studies the theta kernel `New.pairTheta S T α β f` of a pair of hermitian spaces (S, T)
and the theta integral `New.Exchange.thetaIntegral S T α β f`, which is its integral over `[U(T)]`.
When S is split along an isotropic subspace (`New.Space.Splitting`), the terms of the kernel at
rational matrices are invariant under (x, h) ↦ (γ x, γ h) for rational γ in U(T). Some results
concern data with real part a Fock vector `v`, finite part `y ↦ φ (π y)` at the places `A` (where
`π` reads the components at `A`), and the vacuum elsewhere. For such data the file describes how the
two unitary groups act.

## Main definitions and results

* `New.Space.Splitting.exists_tsum_thetaTerm_le`: the terms are absolutely summable, with moderate
  growth in h.
* `New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le`: under a support condition on Ψ the
  sum of their absolute values is bounded in h.
* `New.Space.Splitting.hasIntegrableTerms_integrated_schrodingerOp`: so this sum is integrable over
  the adelic quotient of U(T) (`New.Space.Splitting.HasIntegrableTerms`).
* `New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_stdLevel`, `New.Exchange.thetaIntegral_pairWeil`:
  how the two unitary groups act.
* `New.Exchange.IsTargetBounded`: a growth bound on the kernel, under which the integral is linear
  in the datum (`New.Exchange.exists_linear_thetaIntegral`) and automorphic
  (`New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`).
* `New.Exchange.ReadsAt.isTargetBounded`: the bound holds when `F ≠ 0`, `v` has all moments finite
  and `φ` is locally constant of compact support and vanishes off the right invertible matrices.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)).
* `New.Space.integrated`, `New.Space.schrodingerOp`: The operators f ↦ v ⊗ f for a Fock vector v and
  f ↦ Ψ ⊗ f for a function Ψ on finite adelic vectors.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

/-!
## Terms of the theta kernel at rational matrices

Let S be split along an isotropic subspace (`New.Space.Splitting`, with frames k, l and complement
i). For a rational matrix x, `New.Space.Splitting.thetaTerm` is the term θ((ω(g, h) f)[x]) of the
theta kernel of the pair (S, T), where the slice f ↦ f[x] is `New.Space.Splitting.homSlice`.
-/

/-!
## The theta integral: group actions, linearity and automorphy

`New.Exchange.IsSchwartzVector v` says that all moments of the Fock vector `v` are finite.
`New.schwartzBruhat U` is the space of locally constant functions with compact support that vanish
outside `U`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.CompactlyCoherentSpace

variable {E : Type} {n n' : Type} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s) (T : Space E n' s')
  -- `v` is the real part of a datum: a vector of the Fock model of `Hom(S, T)` at the real places
  {v : Fock.fockSpace (realSigns E (homSigns s s'))} [SemilocalField F]
  {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ} {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)}
  (𝔠 : SplitTameChar E μ)

section

omit [WeilData E]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
/-- If `π` reads the components at `A` and `φ` is locally constant of compact support and
vanishes outside `U`, then `y ↦ φ (π y)` is Schwartz–Bruhat above `A`. -/
lemma ReadsAt.isSchwartzBruhat (h_read : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U) :
    IsSchwartzBruhat A fun x : n' × n → 𝔸f E ↦ φ ((vecToMatrix x).map π) := by
  obtain ⟨-, -, hπ, σ, hσ, h_section, h_idem⟩ := h_read
  -- The compact set is the image of `tsupport φ` under the section `σ`, entry by entry.
  refine ⟨fun x ↦ ?_, hφ.1.comp_continuous (by continuity),
    (fun y ↦ σ ∘ matrixToVec y) '' tsupport φ,
    hφ.2.1.image (by fun_prop [matrixToVec]), fun x hx ↦ ?_⟩
  · -- `π (idem A * a) = π (σ (π a)) = π a`.
    simp [vecToMatrix, Matrix.map, ← h_idem, h_section]
  · exact ⟨(vecToMatrix x).map π, subset_closure hx, funext fun p ↦ h_idem (x p)⟩

end

/-! ### A growth bound, and linearity of the theta integral -/

/-- There are B and C with |θ^{S,T}_{α,β}(f)(g,h)| ≤ C·ht(g)^B for all characters α, β and all
g, h: polynomial growth in g, uniformly in h. -/
def IsTargetBounded (f : 𝒮 (S.hom T)) : Prop :=
  ∃ (B : ℕ) (C : ℝ), ∀ (α β : AutChar E) (g : G E s) (h : G E s'),
    ‖pairTheta S T α β f (g, h)‖ ≤ C * S.height g ^ B

/-- The product of the local fields at the nonempty set `𝔠.ramifiedPlaces` is nontrivial. -/
instance instNontrivialLocProdRamifiedPlaces : Nontrivial (LocProd 𝔠.ramifiedPlaces) := Pi.nontrivial_at 𝔠.nonempty.coe_sort.some

/-! ### The action of the two unitary groups -/

/-! ### Automorphy, and data that satisfy the growth bound -/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.ConstantTerm
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The constant term of a theta integral, unfolded along isotropic lines

The constant term, along an isotropic line of the source space `W'`, of the theta kernel and of the
theta integral over the unitary group of the target space.

* `New.Exchange.constTermAt`: the term of a rational vector of the target; it is 0 unless the vector
  is isotropic.
* `New.Exchange.hasSum_constTermAt`, `New.Exchange.integral_thetaIntegral_lineRadical`: the constant
  term of the theta kernel is the sum of these, and, if the kernel is bounded on the target group
  (`IsTargetBounded`), that of the theta integral is the integral of this sum over the target group.
* `New.Exchange.radicalSubgroup`, `New.Exchange.radicalHaar`: the radical of the stabiliser of a
  line of the target space and its Haar measure; `New.Exchange.lintegral_radicalHaar_conj_lineLevi`
  gives the module of conjugation by the Levi factor.
* `New.Exchange.exists_unfold_constant_term`: if the term of the zero vector vanishes and the
  integrand is integrable, the sum unfolds along the isotropic lines (one orbit, by Witt's theorem)
  to an integral in Iwasawa coordinates.

Throughout, `A : W'.Splitting W Unit` writes the source space `W'` as a hyperbolic plane plus `W`.
Where the target space is `V'`, it is split in the same way by `X : V'.Splitting V Unit`, and
`splittingLine X` is the isotropic line spanned by the vector `X.k`. The bracket `[U(V)]` denotes
the quotient of the adelic unitary group `G E t` of `V` by its rational points.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.radicalElement`, `New.Exchange.lineRadical`, `New.Exchange.lineLevi`:
  elements of the unipotent radical and of the Levi factor of the stabiliser of the isotropic line.
* `New.Space.Splitting.homSlice`: The term f[x], a datum on Hom(W, V), of a datum f on Hom(W', V)
  at the value x on k; θ(f) is the sum of the θ(f[x]) over rational x, and
  `New.Space.Splitting.thetaTerm` is θ((ω(g, h) f)[x]), with ω the Weil representation
  `New.pairWeil` of the pair.
* `New.pairTheta`, `New.Exchange.thetaIntegral`: the theta kernel θ(ω(g, h) f) and its integral
  over h in [U(V)].
* `New.Exchange.lineTerm`: for an adele ξ, the map `lineTerm A X true ξ` from data on Hom(W', V') to
  data on Hom(W, V) sends f to the zero term (the mean along the line of `X`) of the term
  f[ξ • X.k]; the model `false` does the same with the roles of the two lines exchanged.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Units _root_.MulAction _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Submodule _root_.Pointwise _root_.GRHReadable.Function _root_.Function _root_.Equiv _root_.GRHReadable.New.WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  (a b : AutChar E)

/-- The probability measure on the parameters of `lineRadical`: the product of the measures of
adelic matrices modulo rational matrices. Integration against it is the mean over the radical of
the stabiliser of the line modulo its rational points, that is, the constant term. -/
abbrev radicalMeasure : Measure (Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :=
  (ratMatrices E n Unit).quotMeasure.prod (ratMatrices E Unit Unit).quotMeasure

/-- Coordinates on the radical of the stabiliser of a line: a column and a hermitian scalar. -/
abbrev RadicalCoord (E r : Type) [Field E] [CMType E] : Type :=
  Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))

/-- The hermitian part `(b + b*) / 2`. -/
def hermitianPart (b : Matrix Unit Unit (𝔸 E)) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
  ⟨_, .add_star_self (toAdele (2⁻¹ : E) • b)⟩

/-- The point of the radical of the stabiliser of the line of `X` with given coordinates. -/
def radicalPoint (p : RadicalCoord E r) : G E t' := X.radicalElement p.1 p.2.val

omit [WeilData E] in
lemma coe_hermitianPart (b : Matrix Unit Unit (𝔸 E)) :
    (hermitianPart b).val = toAdele (2⁻¹ : E) • (b + bᴴ) := by
  simp [hermitianPart, star_eq_conjTranspose, star_toAdele, smul_add]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The point `X.radicalElement c b` depends only on the hermitian part of `b`. -/
lemma radicalPoint_hermitianPart (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    radicalPoint X (c, hermitianPart b) = X.radicalElement c b := by
  -- `b` enters the matrix only through `b + bᴴ`.
  have h_sum : (hermitianPart b).val + (hermitianPart b).valᴴ = b + bᴴ := by
    simp [coe_hermitianPart, star_toAdele]
    match_scalars <;> grind
  exact G.ext_adeleMatrix (by simp only [radicalPoint, radicalElement, G.adeleMatrix_ofMatrix,
    h_sum])

/-- The coordinates `radicalPoint X` embed a column and a hermitian scalar as a closed subset of
the adelic unitary group of `V'`. -/
lemma isClosedEmbedding_radicalPoint : Topology.IsClosedEmbedding (radicalPoint X) := by
  -- The coordinates are read off from the blocks of the matrix, by a continuous left inverse.
  let blocks (g : G E t') : RadicalCoord E r := (-X.iCoord * g.adeleMatrix * X.lAdelic,
    hermitianPart (-toAdele (j : E) • X.kCoord * g.adeleMatrix * X.lAdelic))
  refine LeftInverse.isClosedEmbedding (f := blocks) ?_
    (by fun_prop [hermitianPart]) (by fun_prop [radicalPoint])
  rintro ⟨c, b, hb⟩
  have hb_eq : bᴴ = b := IsHermitian.eq hb
  have h_iBlock : -X.iCoord * (X.radicalElement c b).adeleMatrix * X.lAdelic = c := by
    simp [radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      G.adeleMatrix_ofMatrix]
  have h_kBlock : -toAdele (j : E) • X.kCoord * (X.radicalElement c b).adeleMatrix * X.lAdelic =
      b + toAdele (2⁻¹ * j : E) • (cᴴ * stdForm E t * c) := by
    simp [radicalElement, hb_eq, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, G.adeleMatrix_ofMatrix]
    match_scalars <;> grind
  -- The second summand is skew-hermitian, as `star j = -j`.
  refine Prod.ext h_iBlock (Subtype.ext ?_)
  simp only [blocks, radicalPoint, h_kBlock, coe_hermitianPart]
  simp [hb_eq, Matrix.mul_assoc, star_toAdele, star_j, conjTranspose_stdForm]
  match_scalars <;> grind

/-- The group law of the radical in coordinates: the columns add, and the hermitian scalars add
with a correction, the hermitian part of the product of `j` (the chosen element of `E` with
`star j = -j`) and the pairing of the two columns for the standard form. -/
lemma radicalPoint_mul (x q : RadicalCoord E r) :
    radicalPoint X x * radicalPoint X q = radicalPoint X
      (x.1 + q.1, x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * q.1) + q.2) := by
  let z : Matrix Unit Unit (𝔸 E) := toAdele (j : E) • x.1ᴴ * stdForm E t * q.1
  have h_part : x.2 + hermitianPart z + q.2 = hermitianPart (x.2.val + z + q.2.val) := by
    ext : 1
    simp [coe_hermitianPart, IsHermitian.eq x.2.prop, IsHermitian.eq q.2.prop]
    match_scalars <;> grind
  rw [h_part, radicalPoint_hermitianPart, radicalPoint, radicalPoint, radicalElement_mul]

/-- The radical of the stabiliser of the line of `X`, as a subgroup of the adelic unitary group of
`V'`: the range of the coordinates `radicalPoint X`. -/
def radicalSubgroup : Subgroup (G E t') :=
  Subgroup.ofDiv (Set.range (radicalPoint X)) (Set.range_nonempty (radicalPoint X)) <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [radicalPoint, radicalPoint, radicalElement_inv, radicalElement_mul]
    exact ⟨_, radicalPoint_hermitianPart X _ _⟩

/-- The radical consists of the elements `X.radicalElement c b`, with `b` not necessarily
hermitian. -/
lemma mem_radicalSubgroup_iff (g : G E t') :
    g ∈ radicalSubgroup X ↔
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)), X.radicalElement c b = g :=
  ⟨fun ⟨⟨c, b⟩, hg⟩ ↦ ⟨c, b, hg⟩,
    fun ⟨c, b, hg⟩ ↦ ⟨(c, hermitianPart b), (radicalPoint_hermitianPart X c b).trans hg⟩⟩

lemma radicalElement_mem_radicalSubgroup (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    X.radicalElement c b ∈ radicalSubgroup X :=
  (mem_radicalSubgroup_iff X _).2 ⟨c, b, rfl⟩

lemma isClosed_radicalSubgroup : IsClosed (radicalSubgroup X : Set (G E t')) :=
  (isClosedEmbedding_radicalPoint X).isClosed_range

/-- The coordinates `radicalPoint X` as a homeomorphism onto the radical. -/
def radicalHomeomorph : RadicalCoord E r ≃ₜ radicalSubgroup X :=
  (isClosedEmbedding_radicalPoint X).toHomeomorph

/-- The measure on the radical that corresponds to the additive Haar measure on its coordinates. -/
def radicalHaar : Measure (radicalSubgroup X) :=
  (volume.prod addHaar).map (radicalHomeomorph X)

/-- The measure `radicalHaar X` is a left Haar measure on the radical. -/
instance isHaarMeasure_radicalHaar : IsHaarMeasure (radicalHaar X) := by
  let e := radicalHomeomorph X
  -- In coordinates a left translation is a skew product of translations.
  have h_inv : IsMulLeftInvariant (radicalHaar X) := by
    refine ⟨fun ⟨_, x, rfl⟩ ↦ ?_⟩
    let T (q : RadicalCoord E r) : RadicalCoord E r :=
      (x.1 + q.1, x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * q.1) + q.2)
    have hT : MeasurePreserving T (volume.prod addHaar) (volume.prod addHaar) :=
      (measurePreserving_add_left _ x.1).skew_product (g := fun c b ↦ (T (c, b)).2)
        (Continuous.measurable (by fun_prop [hermitianPart]))
        (by simp [T, map_add_left_eq_self, Matrix.mul_assoc])
    refine ((e.measurable.measurePreserving _).of_semiconj hT (fun q ↦ ?_) (by fun_prop)).map_eq
    exact Subtype.ext (radicalPoint_mul X x q).symm
  exact { IsFiniteMeasureOnCompacts.map _ e, h_inv,
    e.continuous.isOpenPosMeasure_map e.surjective with }

/-- An integral over the radical, written in the coordinates `radicalPoint X`. -/
lemma lintegral_radicalHaar (f : G E t' → ENNReal) :
    ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X =
      ∫⁻ q : RadicalCoord E r, f (radicalPoint X q) ∂volume.prod addHaar :=
  (radicalHomeomorph X).measurableEmbedding.lintegral_map _

/-- Conjugation by the Levi element `lineLevi X (u, h)`, for an idele `u` and a point `h` of the
adelic unitary group of `V`, multiplies integrals over the radical by `|u| ^ (rk V + 1)`, where
`|u| = ideleAbs u` is the module of `u`. -/
lemma lintegral_radicalHaar_conj_lineLevi (p : (𝔸 E)ˣ × G E t) (f : G E t' → ENNReal)
    (hf : Measurable f) :
    ∫⁻ n : radicalSubgroup X, f (lineLevi X p * n * (lineLevi X p)⁻¹) ∂radicalHaar X =
      ENNReal.ofReal (ideleAbs p.1 ^ (Fintype.card r + 1)) *
        ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X := by
  -- With `p = (u, h)` and `a = u⁻¹`, conjugation acts by `c ↦ h * c * aᴴ` and `b ↦ a * b * aᴴ`;
  -- these maps scale the measures by `|u| ^ rk V` (as `|det h| = 1`) and by `|u|`.
  let a : GL Unit (𝔸 E) := .scalar Unit p.1⁻¹
  let h : GL r (𝔸 E) := p.2.toUnitary
  let C₁ (c : Matrix r Unit (𝔸 E)) : Matrix r Unit (𝔸 E) := h.val * c * (star a).val
  let C₂ (b : selfAdjoint (Matrix Unit Unit (𝔸 E))) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
    ⟨a.val * b.val * star a.val, .conjugate b.prop a.val⟩
  have h_conj (q : RadicalCoord E r) :
      lineLevi X p * radicalPoint X q * (lineLevi X p)⁻¹ = radicalPoint X (Prod.map C₁ C₂ q) :=
    mul_inv_eq_of_eq_mul (X.levi_conj_radicalElement q.1 q.2 a p.2)
  have hC₁ : MeasurePreserving C₁ volume
      (ENNReal.ofReal (ideleAbs ((star a).det ^ Fintype.card r * h.det))⁻¹ • volume) :=
    ⟨Continuous.measurable (by fun_prop), volume_map_mul_mul_adele h (star a)⟩
  have hC₂ : MeasurePreserving C₂ addHaar (ENNReal.ofReal (ideleAbs a.det)⁻¹ • addHaar) :=
    ⟨by fun_prop, map_conjugate_selfAdjoint (a := a) addHaar⟩
  have h_det : ideleAbs h.det = 1 := ideleAbs_eq_one_of_mem_unitary p.2.det.prop
  have hC : MeasurePreserving (Prod.map C₁ C₂) (volume.prod addHaar)
      (ENNReal.ofReal (ideleAbs p.1 ^ (Fintype.card r + 1)) • volume.prod addHaar) := by
    convert hC₁.prod hC₂
    simp [a, h_det, pow_succ', prod_smul_left, prod_smul_right, smul_smul,
      ideleAbs_nonneg_and_ne_zero, det_star, ideleAbs_star]
  rw [lintegral_radicalHaar X fun g ↦ f (lineLevi X p * g * (lineLevi X p)⁻¹),
    lintegral_radicalHaar X f]
  simp only [h_conj]
  exact (hC.lintegral_comp (hf.comp (isClosedEmbedding_radicalPoint X).measurable)).trans
    (lintegral_smul_measure _ _)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The Levi factor meets the radical only in the identity: if the Levi element `lineLevi X p` lies
in the radical, then `p = 1`. -/
lemma eq_one_of_levi_mem_radical {p : (𝔸 E)ˣ × G E t}
    (hp : lineLevi X p ∈ radicalSubgroup X) : p = 1 := by
  obtain ⟨a, g⟩ := p
  obtain ⟨c, b, h_eq⟩ := (mem_radicalSubgroup_iff X _).1 hp
  -- Compare the two diagonal blocks that determine `a` and `g`.
  have h_mat : (lineLevi X (a, g)).adeleMatrix = (X.radicalElement c b).adeleMatrix := by rw [h_eq]
  have ha : a = 1 := by
    simpa [lineLevi, Splitting.levi, radicalElement, ← ext_iff, Matrix.one_apply, Matrix.mul_assoc,
      G.adeleMatrix_ofMatrix, Matrix.mul_add, coord_mul_frame_mul, coord_mul_frame, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul] using congrArg (X.kCoord * · * X.kAdelic) h_mat
  have hg : g.adeleMatrix = 1 := by
    simpa [lineLevi, Splitting.levi, radicalElement, Matrix.mul_assoc, G.adeleMatrix_ofMatrix,
      Matrix.mul_add,
      coord_mul_frame_mul, coord_mul_frame, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      using congrArg (X.iCoord * · * X.iAdelic) h_mat
  exact Prod.ext ha (G.ext_adeleMatrix (hg.trans G.adeleMatrix_one.symm))

section

omit [WeilData E]

/-- Unfolding on the product of the ideles and the adelic unitary group of `V`: the Haar integral
of a measurable `f` is the integral, against the product of the quotient measures, of the sum of
`f (d * m)` over the pairs `d` of a principal idele and a rational point of the group. -/
lemma lintegral_levi_unfold (f : (𝔸 E)ˣ × G E t → ENNReal) (hf : Measurable f) :
    ∫⁻ m : (𝔸 E)ˣ × G E t, f m ∂(haar.prod volume) =
      ∫⁻ m : (𝔸 E)ˣ × G E t, ∑' d : principalAdeleUnits E × V.Γ,
        f (Prod.map (principalAdeleUnits E).subtype V.Γ.subtype d * m)
        ∂((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure := by
  have h_unitary (u : (𝔸 E)ˣ) :
      ∫⁻ h : G E t, f (u, h) = ∑' γ : V.Γ, ∫⁻ h : G E t, f (u, γ * h) ∂V.quotMeasure := by
    rw [← lintegral_orbitMeasure_lintegral (ν := count (α := V.Γ)) (by fun_prop),
      ← lintegral_tsum (by fun_prop)]
    simp only [lintegral_count, Subgroup.smul_def, _root_.smul_eq_mul]
  -- Unfold in the idele variable, then in the unitary one.
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
    ← lintegral_orbitMeasure_lintegral (ν := count (α := principalAdeleUnits E)) (by fun_prop)]
  refine lintegral_congr fun u ↦ ?_
  rw [lintegral_count, lintegral_tsum (by fun_prop), ENNReal.tsum_prod']
  simp [h_unitary, Subgroup.smul_def]

/-- The rational isotropic line of the splitting `X`: the span of the vector `X.k`. -/
def splittingLine : Submodule E (r' → E) := E ∙ X.k.col ()

/-- The rational points of the stabiliser of the isotropic line `splittingLine X`, as a subgroup of
the adelic unitary group of `V'`. -/
def lineStabilizer : Subgroup (G E t') :=
  (stabilizer (U V'.J) (splittingLine X)).map V'.ratEmbed

/-- The rational stabiliser of the isotropic line of `X` consists of the rational points (`V'.Γ`)
that multiply the vector `X.kAdelic` spanning the line by a unit of `E`. -/
lemma mem_lineStabilizer_iff (g : G E t') :
    g ∈ lineStabilizer X ↔
      g ∈ V'.Γ ∧ ∃ ξ : Eˣ, X.ActsOnFrame g (scalar Unit (toAdele ξ.val)) := by
  -- A rational point `γ` fixes the span of `X.k` iff it multiplies `X.k` by a unit `ξ`; pass to
  -- the adeles by the injective map `vecAtPoint`.
  have h_rat (γ : U V'.J) : γ ∈ stabilizer (U V'.J) (splittingLine X) ↔
      ∃ ξ : Eˣ, X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) := by
    have h_frame (ξ : Eˣ) : X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) ↔
        ∀ i : r', ((V'.ratEmbed γ).adeleMatrix *ᵥ V'.vecAtPoint (X.k.col ())) i =
          V'.vecAtPoint (X.k.col ()) i * toAdele ξ.val := by
      simp only [ActsOnFrame, ← ext_iff, Unique.forall_iff, scalar_apply, mul_diagonal]
      rfl
    have h_span : γ ∈ stabilizer (U V'.J) (splittingLine X) ↔
        ∃ ξ : Eˣ, ξ • X.k.col () = γ.val.val *ᵥ X.k.col () := by
      rw [← span_singleton_eq_span_singleton, eq_comm]
      simp [splittingLine, Subgroup.smul_def, Units.smul_def, smul_span]
    simp only [h_span, h_frame, ← V'.vecAtPoint_injective.eq_iff, ← ratEmbed_mulVec_vecAtPoint]
    simp [Units.smul_def, funext_iff, mul_comm (toAdele _), eq_comm]
  simp only [lineStabilizer, Space.Γ, Subgroup.mem_map, MonoidHom.mem_range, h_rat]
  grind

/-- The rational stabiliser of the line is discrete, as a subset of the rational points. -/
instance instDiscreteTopologySubtypeGMemSubgroupLineStabilizer : DiscreteTopology (lineStabilizer X) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology V'.Γ)
    fun g hg ↦ ((mem_lineStabilizer_iff X g).1 hg).1

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The embedding `lineLevi X` of the Levi factor is continuous. -/
lemma continuous_lineLevi : Continuous (lineLevi X) := by
  have h_mat (p : (𝔸 E)ˣ × G E t) : (lineLevi X p).adeleMatrix =
      X.kAdelic * diagonal (fun _ : Unit ↦ p.1⁻¹.val) * X.kCoord +
        X.iAdelic * p.2.adeleMatrix * X.iCoord +
        X.lAdelic * (diagonal fun _ : Unit ↦ p.1.val)ᴴ * X.lCoord := by
    simp [lineLevi, Splitting.levi, G.adeleMatrix_ofMatrix]
  simp only [G.continuous_iff, h_mat]
  fun_prop

end

/-- The Iwasawa decomposition for the isotropic line of `X`: every `g` is the product of an element
of the radical, a Levi element and an element of the maximal compact subgroup. -/
lemma exists_eq_radicalElement_mul_lineLevi_mul (g : G E t') :
    ∃ (c : Matrix r Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (m : (𝔸 E)ˣ × G E t)
      (κ : maxCompact E t'), g = X.radicalElement c z * lineLevi X m * κ := by
  obtain ⟨κ, hκ, a, -, -, c, z, g₀, hg⟩ := X.iwasawa g (wt := 0)
  -- The block `a` is a scalar `u⁻¹`, so `X.levi (a, g₀)` is by definition `lineLevi X (u, g₀)`.
  obtain ⟨u, rfl⟩ : ∃ u : (𝔸 E)ˣ, GeneralLinearGroup.scalar Unit u⁻¹ = a :=
    ⟨a.det⁻¹, by ext <;> simp⟩
  exact ⟨c, z, (u, g₀), ⟨κ, hκ⟩⁻¹, eq_mul_inv_of_mul_eq hg⟩

omit [WeilData E] in
/-- The Levi element of a principal idele `u` and a rational point `g₀` lies in the rational
stabiliser of the isotropic line of `X`. -/
lemma lineLevi_mem_lineStabilizer {u : (𝔸 E)ˣ} (hu : u ∈ principalAdeleUnits E) {g₀ : G E t}
    (hg₀ : g₀ ∈ V.Γ) : lineLevi X (u, g₀) ∈ lineStabilizer X := by
  obtain ⟨ξ, rfl⟩ := hu
  have h_levi : lineLevi X (Units.map (toAdele (E := E)).toMonoidHom ξ, g₀) =
      X.levi (GeneralLinearGroup.map toAdele (.scalar Unit ξ⁻¹), g₀) :=
    congrArg (fun a ↦ X.levi (a, g₀)) (by ext <;> simp)
  -- The element is rational by `h_levi`, and it acts on the line by `ξ⁻¹`.
  exact (mem_lineStabilizer_iff X _).2
    ⟨by simpa only [h_levi] using X.levi_mem_Gamma _ hg₀, ξ⁻¹, X.actsOnFrame_levi _ g₀⟩

/-- An element of the rational stabiliser of the isotropic line of `X` is moved into the radical by
the Levi element of a principal idele and a rational point. -/
lemma exists_radicalElement_eq_mul_lineLevi {g : G E t'} (hg : g ∈ lineStabilizer X) :
    ∃ u ∈ principalAdeleUnits E, ∃ g₀ ∈ V.Γ,
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)),
        X.radicalElement c b = g * lineLevi X (u, g₀) := by
  obtain ⟨⟨γ, hγ⟩, ξ, hξ⟩ := (mem_lineStabilizer_iff X g).1 hg
  -- Levi decomposition `g = radicalElement c b * levi (ξ, g₀)`; the block `g₀` is rational.
  obtain ⟨c, b, a, g₀, h_eq, ha, hg₀⟩ := X.exists_eq_radicalElement_mul_levi hξ
  have hg₀_rat : g₀ ∈ V.Γ := by
    -- The block of the rational point `γ` at `V`, in the rational coordinates of `V`.
    let M : Matrix r r E := V.J⁻¹ * X.iᴴ * V'.J * γ.val.val * X.i
    have hM : M.map toAdele = V.x.val * g₀.adeleMatrix * V.x⁻¹.val := by
      simp [M, ← hγ, iCoord, hg₀, iAdelic, adeleMatrix_ratEmbed, V'.map_J, map_J_inv, Space.ratMap,
        Matrix.mul_assoc, conjTranspose_map_toAdele]
    exact V.mem_Gamma_iff_range.2 (mem_ratMatrices.1 ⟨M, hM⟩)
  obtain rfl : a = .scalar Unit (ξ.map toAdele.toMonoidHom) := Units.ext ha
  refine ⟨_, ⟨ξ, rfl⟩, g₀⁻¹, inv_mem hg₀_rat, c, b, ?_⟩
  simp [lineLevi, ← Prod.inv_mk, h_eq]

/-- The radical is compact modulo its intersection with the rational stabiliser of the isotropic
line of `X`. -/
lemma isCocompact_lineStabilizer_subgroupOf :
    ((lineStabilizer X).subgroupOf (radicalSubgroup X)).IsCocompact := by
  obtain ⟨K, hK, h_cover⟩ := exists_isCompact_rat_mul_radicalElement_mem X
  refine ⟨_, hK.preimage_val (isClosed_radicalSubgroup X), fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨c, b, rfl⟩ := (mem_radicalSubgroup_iff X g).1 hg
  obtain ⟨y, z, hγ, hγK⟩ := h_cover c b
  have h_stab : X.radicalElement y z ∈ lineStabilizer X :=
    (mem_lineStabilizer_iff X _).2 ⟨hγ, 1, by simp [actsOnFrame_radicalElement, ActsOnFrame]⟩
  exact ⟨⟨_, radicalElement_mem_radicalSubgroup X y z⟩, h_stab, hγK⟩

/-- Iwasawa coordinates modulo the rational stabiliser `P` of the isotropic line of `X`. Let `F` be
measurable and left invariant under the radical (the `X.radicalElement x y`) and under `P`. Put
`Θ ((u, h), κ) = |u| ^ (rk V + 1) F (lineLevi X (u, h) κ)`, and let `ν` be the product of the
quotient measures for ideles `u` modulo `Eˣ` and for `h` modulo the rational points, and of the
Haar measure for `κ` in the maximal compact subgroup. If `Θ` is integrable, then `F` is integrable
modulo `P`, and its integral is `c` times that of `Θ`, where `c ≠ 0` does not depend on `F`. -/
lemma exists_integral_lineStabilizer :
    ∃ c ≠ (0 : ℝ), ∀ F : G E t' → ℂ, Measurable F →
      (∀ (x : Matrix r Unit (𝔸 E)) (y : Matrix Unit Unit (𝔸 E)) (h : G E t'),
        F (X.radicalElement x y * h) = F h) →
      (lineStabilizer X).FixesLeft F →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * F (lineLevi X (u, h) * κ)
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      Integrable Θ ν →
        Integrable F ((lineStabilizer X).quotMeasure volume) ∧
        ∫ h : G E t', F h ∂(lineStabilizer X).quotMeasure volume = c * integral ν Θ := by
  -- Check the hypotheses of `integral_quotMeasure_iwasawa` for the radical, the Levi factor and
  -- its rational points `δ d`.
  let δ : principalAdeleUnits E × V.Γ → (𝔸 E)ˣ × G E t :=
    Prod.map (principalAdeleUnits E).subtype V.Γ.subtype
  have h_iwasawa (g : G E t') :
      ∃ (n : radicalSubgroup X) (m : (𝔸 E)ˣ × G E t) (κ : maxCompact E t'),
        g = n * lineLevi X m * κ := by
    obtain ⟨c, z, h_eq⟩ := exists_eq_radicalElement_mul_lineLevi_mul X g
    exact ⟨⟨_, radicalElement_mem_radicalSubgroup X c z⟩, h_eq⟩
  have h_decomp (g : G E t') (hg : g ∈ lineStabilizer X) :
      ∃ d : principalAdeleUnits E × V.Γ, g * lineLevi X (δ d) ∈ radicalSubgroup X := by
    obtain ⟨u, hu, g₀, hg₀, h_rad⟩ := exists_radicalElement_eq_mul_lineLevi X hg
    exact ⟨(⟨u, hu⟩, ⟨g₀, hg₀⟩), (mem_radicalSubgroup_iff X _).2 h_rad⟩
  obtain ⟨c, hc, h_unfold⟩ := integral_quotMeasure_iwasawa
    (fun m : (𝔸 E)ˣ × G E t ↦ ideleAbs m.1 ^ (Fintype.card r + 1)) (μ := volume)
    (ν := haar.prod volume) (κ := haar) (i := lineLevi X) (α := _) (hi := continuous_lineLevi X)
    (hN := isClosed_radicalSubgroup X) (hw := by fun_prop) (hw_pos := by simp [ideleAbs_pos])
    (h_dec := h_iwasawa) (h_conj := lintegral_radicalHaar_conj_lineLevi X)
    (h_triv := fun _ ↦ eq_one_of_levi_mem_radical X)
    (hδ := .prodMap Subtype.val_injective Subtype.val_injective) (hα := lintegral_levi_unfold)
    (hδ_mem := fun d ↦ lineLevi_mem_lineStabilizer X d.1.prop d.2.prop) (hΓ := h_decomp)
    (h_cocpt := isCocompact_lineStabilizer_subgroupOf X)
  refine ⟨c, hc, fun F hF h_rad h_stab ↦ h_unfold F hF (fun n hn h ↦ ?_) h_stab⟩
  obtain ⟨x, y, rfl⟩ := (mem_radicalSubgroup_iff X n).1 hn
  exact h_rad x y h

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.IntegralAsCosetSum
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals over a quotient as finite sums over cosets with controlled multiplicity

A finite set of cosets serves as a weighted fundamental domain. For subgroups `S`, `A`, `J` of `H`
and a finite `T ⊆ H ⧸ J`:
* `New.Seesaw.coverMultiplicity`: the number of classes in `S ⧸ (S ⊓ A)` that have a
  representative `r` with `t ∈ r • T` (zero if infinite).
* `New.Seesaw.exists_finset_coverMultiplicity_dvd_pow`: for `H = New.Gf E ι`, levels `J ≤ A` and a
  compact `D` on which the `q ^ n`-th powers of conjugates of `J` fall into `A`, a `T` stable under
  `S ⊓ A` whose multiplicities divide powers of `q` at the points of `T` and at the points with a
  given property that forces their `S`-orbit to meet `D`.
* `New.Grading.exists_integral_eq_sum_over_cut`: if the periods of a function over the Bessel
  subgroup factor over `T` and the multiplicities are non-zero on its support, its integral over the
  quotient of the adelic group `New.G E ε` by the rational points of `New.Grading.besselGroup` is a
  constant times a sum over `T` weighted by the inverse multiplicities.

In these names, a "cut" is such a finite set `T` of cosets.

Notions from other files:
* `New.G E ε = New.GInf E ε × New.Gf E ι`: the adelic unitary group, with its infinite and finite
  parts.
* `New.IsLevel J`: `J` is an open subgroup of the compact open subgroup `New.stdLevel E ι` of
  integral points of `New.Gf E ι`; its index there is `New.stdLevelIndex J`.
* `New.Grading.besselGroup`: the Bessel (Fourier–Jacobi) subgroup of `New.G E ε` attached to a
  grading, with finite part `New.Grading.besselFin` and rational points `New.Grading.ratBessel`.
* `Subgroup.quotMeasure`: the measure on a group that computes integrals over the quotient by a
  subgroup acting on the left; `New.Grading.besselMeasure` is this measure for the quotient of the
  Bessel subgroup by its rational points.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.QuotientGroup _root_.MulAction _root_.GRHReadable.Set _root_.Set _root_.Pointwise _root_.ProbabilityTheory

namespace New.Seesaw

section Group

variable {H : Type*} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J))

/-- A union of `n ≥ 1` left cosets of a measurable subgroup `J` has measure `n * μ J` for any left
invariant measure `μ`. -/
lemma measure_union_cosets [MeasurableSpace H] [MeasurableMul H] {μ : Measure H}
    [IsMulLeftInvariant μ] (hJ : MeasurableSet (J : Set H)) {s : Set (H ⧸ J)} (hs : ncard s ≠ 0) :
    μ (QuotientGroup.mk (s := J) ⁻¹' s) = s.ncard * μ J := by
  lift s to Finset (H ⧸ J) using finite_of_ncard_ne_zero hs
  have h_class (t : H ⧸ J) :
      MeasurableSet (mk (s := J) ⁻¹' {t}) ∧ μ (mk (s := J) ⁻¹' {t}) = μ J := by
    obtain ⟨g, rfl⟩ := mk_surjective t
    -- The fibre over the class of `g` is the coset `g • J`.
    rw [show mk (s := J) ⁻¹' {↑g} = g • (J : Set H) from eq_class_eq_leftCoset J g, measure_smul]
    exact ⟨hJ.const_smul g, rfl⟩
  simp [← sum_measure_preimage_singleton _ fun t _ ↦ (h_class t).1, h_class]

end Group

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

/-- Let `J` be a level in the finite adelic unitary group `Gf E ι` (an open subgroup of the group
`stdLevel E ι` of integral points, which has volume one), `T` a finite set of cosets of `J`, and
`c`, `b` functions on `Gf E ι ⧸ J`. The integral over `Gf E ι` of `c • b` cut off to `T` is its sum
over `T` divided by the index `stdLevelIndex J` of `J` in `stdLevel E ι`. -/
lemma integral_indicator_smul_quotient {J : Subgroup (Gf E ι)} [hJ : IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (c : Gf E ι ⧸ J → NNReal) (b : Gf E ι ⧸ J → ℂ) :
    ∫ g : Gf E ι, indicator T c (g : Gf E ι ⧸ J) • b g =
      (stdLevelIndex J : ℂ)⁻¹ * ∑ t ∈ T, c t * b t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  have h_index : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero hJ.isOpen
  -- `stdLevel E ι` has volume one, so `J` has volume one over its index.
  have h_vol : volume (J : Set (Gf E ι)) = (↑(stdLevelIndex J))⁻¹ := by
    simpa [inter_eq_left.mpr hJ.le, stdLevelIndex] using
      measure_inter_eq_inv_relIndex (H := J) isCompact_stdLevel hJ.isOpen volume (by simp)
  -- Push forward to `Gf E ι ⧸ J`, where each point has mass `volume J`.
  set μ : Measure (Gf E ι ⧸ J) := volume.map QuotientGroup.mk with hμ
  have h_mass (t : Gf E ι ⧸ J) : μ {t} = (↑(stdLevelIndex J))⁻¹ := by
    simp [hμ, map_apply measurable_coe, measure_union_cosets hJ.isOpen.measurableSet, h_vol]
  have h_int : IntegrableOn (fun t : Gf E ι ⧸ J ↦ c t • b t) T μ := by
    rw [← biUnion_of_singleton (T : Set (Gf E ι ⧸ J))]
    exact (integrableOn_finite_biUnion T.finite_toSet).2 fun t _ ↦
      integrableOn_singleton (hx := by simp [h_mass, h_index.pos])
  calc
    _ = ∫ t : Gf E ι ⧸ J, indicator T c t • b t ∂μ :=
      (integral_map measurable_coe.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))).symm
    _ = ∫ t in T, c t • b t ∂μ := by
      simp only [← indicator_smul_apply_left, integral_indicator T.measurableSet]
    _ = _ := by
      rw [setIntegral_finset _ h_int, T.mul_sum]
      simp [real_def, h_mass, NNReal.smul_def]

end Levels

end New.Seesaw
end GRHReadable
end


