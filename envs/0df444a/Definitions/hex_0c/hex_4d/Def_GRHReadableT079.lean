-- Prove2me | Definitions.hex_0c.hex_4d.Def_GRHReadableT079
-- name    : GRHReadableT079
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:25:58.30573+00:00
-- url     : https://prove2.me/theorems/0c4d670b-a47e-587f-8297-cda5c38642b4
-- title:
--   Definitions bundle GRHReadableT079 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 73 declarations of that development: 10 definitions, 1 instance and 62 theorems. The definitions and types are `GRHReadable.New.FockDualPair.centre`, `GRHReadable.New.FockDualPair.lower`, `GRHReadable.New.FockDualPair.quadraticOp`, `GRHReadable.New.FockDualPair.quarticOp`, `GRHReadable.New.FockDualPair.raise`, `GRHReadable.New.GlModule.centredCasimir`, `GRHReadable.New.GlModule.generatedModule`, `GRHReadable.New.HCParam.dsAction`, `GRHReadable.New.Selmer.cyclotomicInv`, `GRHReadable.New.rightRegularL2`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Landherr`, `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`, `Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs`, `Lib.DiscreteSeries.Theta.CasimirComparison`, `Lib.DiscreteSeries.Theta.FockDualPair`, `Lib.DiscreteSeries.Theta.FockJointHarmonics`, `Lib.GLn.SchurModule.SchurOrthogonality`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.Weil.Fock.OscillatorPair`, `Lib.Weil.Fock.PolynomialVectors`, `Lib.Weil.MixedModel.NamedData`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT063`, `GRHReadableT064` and `GRHReadableT065` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT093`, `GRHReadableT094` and `GRHReadableT095`; the proof of `GRHReadable_New_DiscreteModule_local_duality_card_dvd`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_a3.hex_b9.Def_GRHReadableT064
import Definitions.hex_36.hex_f4.Def_GRHReadableT065

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The inverse of the ℓ-adic cyclotomic character of Gal(Ω/E), with values in the ℤ_ℓ-algebra
Λ. -/
def cyclotomicInv : Gal(Ω/E) →* Λ :=
  (Units.coeHom Λ).comp (cyclotomicCharIn (Γ := Gal(Ω/E)) Λ Ω ℓ)⁻¹

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles

Let `E` be a CM field with `New.HasPrimitiveRoot5040 E`, and let `F` be its maximal real subfield.
The file starts with a result on sums of two squares in quadratic algebras over `F`. It then proves
Landherr's theorem: a hermitian space that has an orthonormal frame at the finite places is
determined up to rational isometry by its signs at the infinite places. Finally it proves the Hasse
principle for cocycles of a cyclic Galois group of prime order in the definite unitary group, which
is used for base change. There `E' / E` is a Galois extension of CM fields of prime degree, and
`σ ≠ 1` generates its group.

## Main definitions and results

* `New.exists_sq_add_sq_quadraticAlgebra`: for `E` with a CM type, a totally positive `p` in `F` is
  a sum of two squares in `F[X] / (X² - (q p - B²))` for every `B` in `F`. This holds when `p` has
  valuation `1` outside a set `S` of finite places of `E`, and `q` has valuation `1` at the places
  of `S` and at their complex conjugates.
* `New.Core.exists_form_eq_one`: a hermitian matrix representing `1` over the adeles does so over
  `E`.
* `New.Core.exists_rat_frame_of_adelic`: the same for a diagonal matrix of signs, by induction on
  the columns.
* `New.Space.landherr`, `New.Space.exists_x_eq_and_ratEmbed_conj_eq`: two spaces with the same signs
  differ by a rational change of basis and by moving the point.
* `New.U.hasse_principle_coboundary`: a cocycle that splits over the finite adeles splits
  rationally; the proof combines Hilbert 90 for `GL n` with Landherr's theorem `New.Space.landherr`.

Notions from other files:
* `New.CMType`: makes the field `E` a CM number field with a chosen complex embedding `Φ w` of `E`
  for each infinite place `w`.
* `New.𝔸`: the product of one copy of `ℂ` for each infinite place of `E` and the finite adeles
  `𝔸f E`; this is the adele ring of `E` when `E` is totally complex.
* `New.Space`: a hermitian space with a point. It is a matrix `J` over `E` and `x : GL n (𝔸 E)`
  with `xᴴ J x` equal to `New.stdForm E s`, which is `diag(s)` at the infinite places and `1` at
  the finite places.

## Relation to the literature

Known result: Landherr's Hasse principle for hermitian forms. The Hasse principle is proved only
for adelically unimodular spaces of equal signature over a CM field containing the roots of unity of
order 5040. It uses Hasse's norm theorem and strong approximation for the adeles instead of
Hasse-Minkowski. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.
-/

/-!
## A totally positive number as a sum of two squares

Here `QuadraticAlgebra F μ 0` is `F[X] / (X² - μ)`.
-/

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Cohomology _root_.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Function _root_.Function

-- `s` gives the signs of a space at the infinite places.
variable {E : Type} {n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `E` be a CM field and `σ` an adele of `E`, written as a `1 × 1` matrix. Then there are
adeles `a` and `b = 1 + σ a` of the same norm: `ā a = b̄ b`. -/
lemma Core.exists_norm_eq_norm_one_add_mul (σ : Matrix Unit Unit (𝔸 E)) :
    ∃ a b : Matrix Unit Unit (𝔸 E), 1 + σ * a = b ∧ aᴴ * a = bᴴ * b := by
  -- At a complex place take `a = b = (1 - x)⁻¹`, or `a = -1/2`, `b = 1/2` if `x = 1`.
  have h_inf (x : ℂ) : ∃ a b : ℂ, 1 + x * a = b ∧ star a * a = star b * b := by
    by_cases hx : x = 1
    · exact ⟨-2⁻¹, 2⁻¹, by norm_num [hx], by simp⟩
    · exact ⟨(1 - x)⁻¹, (1 - x)⁻¹, by field [sub_ne_zero.2 (Ne.symm hx)], rfl⟩
  have h_fin (x : 𝔸f E) : ∃ a b : 𝔸f E, 1 + x * a = b ∧ star a * a = star b * b := by
    -- Patch `x (1 - x)` and `1 + x` along an idempotent `e` to an adele `d` dividing both.
    obtain ⟨e, d, p, q, he, hd, hp, hq⟩ : ∃ e d p q : 𝔸f E, e * e = e ∧
        d = x * (1 - x) - e * (x * (1 - x) - (1 + x)) ∧ x * (1 - x) = d * p ∧ 1 + x = d * q := by
      obtain ⟨e, he, ⟨p, -, hp⟩, -, q, -, hq⟩ := by
        simpa [-IsIdempotentElem.mul_one_sub_self] using isValuationPair_Ô (x * (1 - x)) (1 + x)
      exact ⟨e, _, p, q, he, rfl, hp, hq⟩
    -- As `(2 - x) (1 + x) - x (1 - x) = 2` is a unit, so is `d`, with inverse `z`.
    obtain ⟨t, ht⟩ : ∃ t : 𝔸f E, t * 2 = 1 :=
      mod_cast (isUnit_natCast_finAdele (E := E) two_ne_zero).exists_left_inv
    set z : 𝔸f E := t * ((2 - x) * q - p)
    have hz : z * d = 1 := by linear_combination ht - t * (2 - x) * hq + t * hp
    refine ⟨z * (x * (1 - e) - star e), z * (x * (1 - star e) + e), ?_, ?_⟩
    · -- The second bracket minus `x` times the first is `d`.
      linear_combination (-1 : 𝔸f E) * hz + z * hd
    · -- Both brackets have norm `x x̄ (1 - e) (1 - ē) + e ē`, because `e` and `ē` are idempotent.
      have he_star : star e * star e = star e := by rw [← star_mul, he]
      simp only [star_mul', star_sub, star_add, star_one, star_star]
      linear_combination star z * z * (x + star x) * (he_star + he)
  choose a b hab using h_inf
  obtain ⟨a', b', h_shear, h_norm⟩ := h_fin (σ () ()).2
  refine ⟨of fun _ _ ↦ (fun w ↦ a ((σ () ()).1 w), a'),
    of fun _ _ ↦ (fun w ↦ b ((σ () ()).1 w), b'), ?_, ?_⟩
  · simp [← ext_iff, mul_apply, Prod.ext_iff, hab, h_shear, funext_iff]
  · simpa [← ext_iff, mul_apply, Prod.ext_iff, h_norm, funext_iff] using fun w ↦ (hab _).2

/-- Let `J` be hermitian, `c * c = 1`, `wᴴ (c J) w = 1`, and let `J'` be `J` projected to the
orthogonal complement of `w`. For a matrix `A` there is `A'`, namely `A` with its columns projected
to that complement and `w` added to column `j`, with `A'ᴴ J A' = Aᴴ J' A + c eⱼ eⱼᵀ`. -/
lemma Core.exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {c : E}
    (hc_star : star c = c) (hc : c * c = 1) {w : Matrix n Unit E} (hw : wᴴ * (c • J) * w = 1)
    (A : Matrix n n E) (j : n) :
    ∃ A' : Matrix n n E,
      A'ᴴ * J * A' = Aᴴ * (J - c • J * w * wᴴ * J) * A + Matrix.single j j c := by
  let J' : Matrix n n E := J - c • J * w * wᴴ * J
  let β : Matrix Unit n E := -c • wᴴ * J * A + Matrix.single () j 1
  have hw_norm : wᴴ * J * w = c • 1 := by simp [← hw, smul_smul, hc]
  have hJ'_w : J' * w = 0 := by
    simp [J', Matrix.sub_mul, Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have hw_J' : wᴴ * J' = 0 := by
    simp [J', Matrix.mul_sub, ← Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have h_pair : wᴴ * J * (A + w * β) = c • Matrix.single () j 1 := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hw_norm, β, smul_smul, hc]
  use A + w * β
  calc _ = (A + w * β)ᴴ * J' * (A + w * β) +
          c • ((wᴴ * J * (A + w * β))ᴴ * (wᴴ * J * (A + w * β))) := by
        simp [J', hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Aᴴ * J' * A + Matrix.single j j c := by
        simp [h_pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hJ'_w, hw_J', hc, hc_star,
          ← Matrix.mul_assoc J' w]

end New

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-! ### The filtration generated by a vector -/

attribute [local simp] _root_.GRHReadable.New.GlModule.E_mem_filtration_succ
/-- For ε_a = ε_b, every step M_s of the filtration is stable under E_ab. -/
theorem E_mem_filtration (hy : y ∈ ρ.filtration ε x s) (h_sign : ε a = ε b) :
    ρ.E a b y ∈ ρ.filtration ε x s := by
  induction s generalizing y with
  | zero =>
    -- Step zero is an intersection of subspaces that are stable under `ρ.E a b` when `ε a = ε b`.
    exact mem_sInf.2 fun W ⟨hx, h_stable⟩ ↦ h_stable a b h_sign (mem_sInf.1 hy W ⟨hx, h_stable⟩)
  | succ s ih =>
    -- Step `s + 1` is spanned by the vectors `v` and `ρ.E c d v` with `v` in step `s`.
    suffices H : ρ.filtration ε x (s + 1) ≤ (ρ.filtration ε x (s + 1)).comap (ρ.E a b) from H hy
    refine sup_le (fun v hv ↦ E_mem_filtration_succ hv) (iSup₂_le fun c d ↦ ?_)
    rintro _ ⟨v, hv : v ∈ ρ.filtration ε x s, rfl⟩
    -- Commute `ρ.E a b` past `ρ.E c d`; each term of the commutator is a matrix unit or zero.
    rw [mem_comap, E_apply_E_apply]
    refine add_mem (E_mem_filtration_succ (ih hv)) (sub_mem ?_ ?_) <;> split_ifs <;> simp [hv]

/-- The gl_n-module U(gl_n)x generated by x: the least subspace that contains x and is stable under
all E_ab, with the restricted action. -/
noncomputable def generatedModule (x : M) : GlModule n ↥(ρ.filtration 1 x 0) :=
  ρ.restrictTo (ρ.filtration 1 x 0) fun X ↦
    (End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun y hy ↦ by
      simp only [ρ.apply_eq_sum X, LinearMap.sum_apply, LinearMap.smul_apply]
      exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ smul_mem _ _ (E_mem_filtration hy rfl)

/-- If the full Casimir operator acts on x by the scalar c, it acts by c on the whole module
U(gl_n)x generated by x. -/
theorem casimirK_generatedModule (hx : ρ.casimirK 1 x = c • x) (y : ↥(ρ.filtration 1 x 0)) :
    (ρ.generatedModule x).casimirK 1 y = c • y := by
  ext1
  rw [SetLike.val_smul, ← casimirK_eq_smul_of_mem_filtration y.2 hx]
  simp only [casimir, LinearMap.sum_apply, End.mul_apply, Submodule.coe_sum]
  -- A restricted operator is the operator itself on the underlying vector.
  rfl

end New.GlModule

/-!
## Casimir values on K-highest vectors and the bound for weights Λ + ν

The Casimir operators evaluated on K-highest vectors (`New.HCParam.IsKHighest`: E_aa x = ν_a x, and
E_ab x = 0 when ε_a = ε_b and l_b < l_a).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Let `x` be a highest vector of weight `u` for the order `-o` and the blocks of `ε'` (see
`New.HCParam.IsKHighest.apply_triangular`), with `o` injective, and let `c` be a coefficient map for
`ρ` (`s ↦ c (h * expU (s • Y)) v` has derivative `c (h * expU (s • Y)) (ρ Y v)` for `Y` in the Lie
algebra). Right multiplication by an element `t` of `U(diag ε)` that is triangular for `o`
multiplies `c h x` by `diagChar u t = ∏ i, t i i ^ u i`. -/
theorem HCParam.IsKHighest.coef_mul_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (h t : USign ε) (ht : IsBorelMatrix o t) :
    c (h * t) x = diagChar u t • c h x := by
  -- `t` is diagonal with entries `exp (θ i * I)`, so `t = exp Y` with `Y` diagonal.
  obtain ⟨θ, hθ⟩ := ht.exists_eq_diagonal_exp ho
  let Y : unitaryLie (signMatrix ε) :=
    ⟨diagonal fun a ↦ θ a * I, by simp [unitaryLie, signMatrix, mul_comm]⟩
  have exp_Y : expU Y = t := Subtype.ext (Units.ext (by simp [hθ, Y, exp_diagonal, exp_eq_exp_ℂ]))
  let lam : ℂ := ∑ a : n, u a * (θ a * I)
  have act_Y : ρ Y x = lam • x := by
    simp [hx.apply_triangular ho Y (diagonal_mem_blockDiagAlg _) (blockTriangular_diagonal _),
      lam, Y]
  -- Along `expU (s • Y)` the coefficient grows by the weight `lam` of `Y`; the factor `cexp` undoes
  -- it, so `f` is constant.
  let f (s : ℝ) : X := cexp ((1 - s) * lam) • c (h * expU (s • Y)) x
  have deriv_zero (s : ℝ) : HasDerivAt f 0 s := by
    have factor : HasDerivAt (fun s : ℝ ↦ cexp ((1 - s) * lam)) (cexp ((1 - s) * lam) * -lam) s :=
      ((hasDerivAt_mul_const lam).comp_const_sub 1 (s : ℂ)).cexp.comp_ofReal
    exact (factor.smul (hc h Y x s)).congr_deriv (by rw [act_Y, map_smul]; module)
  have f_const : f 1 = f 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (deriv_zero s).differentiableAt) (fun s ↦ (deriv_zero s).deriv) 1 0
  simpa [f, lam, exp_Y, hθ, exp_sum, exp_int_mul, diagChar] using f_const

variable [CompleteSpace X]

/-- The matrices `lowerLiePart ε ε' o 0 Z` and `Z` have the same entries below the diagonal for `o`
inside the blocks of `ε'`. -/
lemma lowerMask_lowerLiePart_zero (Z : Matrix n n ℂ) :
    lowerMask ε' o (lowerLiePart ε ε' o 0 Z) = lowerMask ε' o Z := by
  ext i j
  by_cases h_lower : o j < o i ∧ ε' i = ε' j
  · simp [lowerLiePart, signMatrix, h_lower, h_lower.1.asymm]
  · simp [h_lower]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.New.U end GRHReadable.New.U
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

/-! ## c_λ as a smooth function on U(diag ε) -/

/-! ## The Casimir eigenvalue of c_λ -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.Matrix.Norms.L2Operator _root_.ContinuousMap _root_.GRHReadable.New.GlModule _root_.GRHReadable.New.U _root_.GRHReadable.New.HCParam

variable {n : Type _} [Fintype n] {ε : n → ℤˣ} {h : ℕ}

/-- For a parameter `l = 2λ` of gap `h`, the eigenvalue |λ|² − |ρ|² = `HCParam.casimirValue l` is
the value `casimirKValue` that the Casimir operator takes on a lowest weight vector of weight
`λ + ρ`, that is, a highest vector for the roots positive for `-l`, all pairs of indices counting
as compact (`compactForm`). -/
theorem casimirValue_eq_casimirKValue_paramAddRho [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) :
    (l.casimirValue : ℂ) = (-l).compactForm.casimirKValue (paramAddRho l) := by
  -- Substitute `l = 2 (λ + ρ) - 2ρ`; the positive roots for `-l` are the negatives of those of `l`.
  simp [casimirKValue, casimirValue, twoRho_neg, ← sub_eq_of_eq_add (two_mul_paramAddRho hl _)]
  simp only [twoRho, Pi.top_apply, Prop.top_eq_true, true_and]
  grind

/-- Let `l` have gap `h`, let `y` be in U(diag ε), `k` in K and `a⁻¹ y` accretive. Let `F`, with
values in continuous functions on K, be differentiable at `y`, and let `F x k` agree for matrices
`x` near `y` with the integrand of Flensted-Jensen's integral at `(a, a⁻¹ x)`, a quotient of
products of principal minors `weightMinors`. For `l i ≤ l j`, the derivative of `F` in the direction
`y (k E_ij k⁻¹)`, evaluated at `k`, is `(λ + ρ) i` times `F y k` if `i = j` and zero otherwise,
where λ + ρ = `paramAddRho l`. -/
theorem fderiv_flenstedJensen_integrand_single [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) {a : Matrix n n ℂ} {F : Matrix n n ℂ → C(maxCompactU ε, ℂ)} {y : USign ε}
    (k : maxCompactU ε)
    (hF : ∀ᶠ x : Matrix n n ℂ in nhds (y : Matrix n n ℂ), F x k =
      weightMinors l.lowestKType (a * k) * starRingEnd ℂ (weightMinors l.lowestKType k) /
        weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (a⁻¹ * x) * k))
    (hF_diff : DifferentiableAt ℂ F y) (h_acc : (a⁻¹ * y).IsAccretive) {i j : n} (hij : l i ≤ l j) :
    fderiv ℂ F y ((y : Matrix n n ℂ) * ((k : Matrix n n ℂ) * single i j 1 * (k : GL n ℂ)⁻¹.val)) k =
      (if i = j then (paramAddRho l i : ℂ) else 0) * F y k := by
  -- Under `y ↦ c t = y * (k * t * k⁻¹)` with `t` triangular for `l` the integrand is multiplied by
  -- `diagChar (paramAddRho l) t`, because the argument of `weightMinors (-paramAddRho l)` is
  -- multiplied by `t` on the right.
  let c : Matrix n n ℂ → Matrix n n ℂ := fun t ↦ y * (k * t * (k : GL n ℂ)⁻¹.val)
  have h_equivariant : ∀ᶠ x : Matrix n n ℂ in nhds (y : Matrix n n ℂ), ∀ t ∈ blockDiagAlg 1,
      IsBorelMatrix (- -l) t → x = c t → F x k = diagChar (paramAddRho l) t * F y k := by
    filter_upwards [hF] with x hx t t_mem t_tri x_eq
    have h_arg :
        (k : Matrix n n ℂ)ᴴ * (a⁻¹ * c t) * k = (k : Matrix n n ℂ)ᴴ * (a⁻¹ * y) * k * t := by
      simp [c, mul_assoc, GeneralLinearGroup.det_ne_zero]
    rw [hx, hF.self_of_nhds, x_eq, h_arg,
      hl.isKDominant_neg_paramAddRho.weightMinors_mul_borel hl.injective
        (h_acc.conjTranspose_mul_mul (GeneralLinearGroup.det_ne_zero _)).det_ne_zero t_mem
        (by rwa [neg_neg] at t_tri)]
    simp [diagChar, field]
  -- Differentiate along `t = 1 + s • single i j 1`, which is triangular as `l i ≤ l j`.
  have h_direction (s : ℂ) : ↑y + s • c (single i j 1) = c (1 + s • single i j 1) := by
    simp [c, mul_add, add_mul, -smul_single]
  exact fderiv_eq_of_borel_equivariant 1 (f := evalCLM ℂ k ∘ F) (o := -l)
    ((evalCLM ℂ k).hasFDerivAt.comp _ hF_diff.hasFDerivAt) (neg_le_neg hij) rfl c h_equivariant
    h_direction

/-- Let `l = 2λ` have gap `h` (distinct entries congruent to `card n - 1` mod 2, with
|λ_i − λ_j| ≥ h whenever ε_i ≠ ε_j), let `f` be a smooth function on U(diag ε) with values in `E`,
let `L` be a continuous linear form on `E` and `k` an invertible matrix. Suppose that near `g` the
function `L ∘ f` is a lowest weight vector of weight λ + ρ = `paramAddRho l` in the basis
`k E_ab k⁻¹` of gl_n, acting by right derivatives. Then the Casimir operator `casimirK 1` of gl_n
multiplies the value of `L ∘ f` at `g` by |λ|² − |ρ|² = `l.casimirValue`. -/
theorem apply_casimirK_rightDeriv_of_lowest_weight [DecidableEq n] {l : HCParam (n := n) ε}
    (hl : l.HasGap h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : SmoothU ε E)
    (L : E →L[ℂ] ℂ) (k : GL n ℂ) (g : USign ε)
    (h_lowest : ∀ a b : n, l a ≤ l b → ∀ᶠ y : USign ε in nhds g,
      L ((rightDeriv ε E (k.val * single a b 1 * k⁻¹.val) f).val y) =
        (if a = b then (paramAddRho l a : ℂ) else 0) * L (f.val y)) :
    L (((rightDeriv ε E).casimirK 1 f).val g) = l.casimirValue * L (f.val g) := by
  -- The germs at `g` of the functions `L ∘ u` form a module `σ`, as right derivatives are local.
  let germ : SmoothU ε E →ₗ[ℂ] Germ (nhds g) ℂ :=
    { toFun u := Germ.ofFun (L ∘ u.val)
      map_add' u v := congrArg Germ.ofFun (funext fun y ↦ L.map_add (u.val y) (v.val y))
      map_smul' c u := congrArg Germ.ofFun (funext fun y ↦ L.map_smul c (u.val y)) }
  have h_ker (X : Matrix n n ℂ) (u : SmoothU ε E) (hu : germ u = 0) :
      germ (rightDeriv ε E X u) = 0 :=
    have h_zero : (0 : SmoothU ε ℂ).val =ᶠ[nhds g] L ∘ u.val := Germ.coe_eq.1 hu.symm
    have h_deriv : (rightDeriv ε ℂ X 0).val =ᶠ[nhds g] L ∘ (rightDeriv ε E X u).val :=
      rightDeriv_comp_clm L h_zero
    h_deriv.germ_eq.symm.trans (by simp)
  obtain ⟨σ, hσ⟩ : ∃ σ : GlModule n germ.range, ∀ (X : Matrix n n ℂ) (u : SmoothU ε E),
      σ X (germ.rangeRestrict u) = germ.rangeRestrict (rightDeriv ε E X u) :=
    (rightDeriv ε E).exists_action_on_range germ h_ker
  -- In the basis `k E_ab k⁻¹`, given by `σ.adTwist k`, the germ of `L ∘ f` is a highest vector.
  have highest : (-l).compactForm.IsKHighest (σ.adTwist k) (paramAddRho l)
      (germ.rangeRestrict f) := by
    refine .of_E_eq_smul fun a b _ hab ↦ (hσ _ f).trans (Subtype.ext ?_)
    -- As germs at `g`, this is the hypothesis on `L ∘ f`.
    exact Germ.coe_eq.2 (h_lowest a b (neg_le_neg_iff.1 hab))
  -- On a highest vector the Casimir, which does not depend on the basis, is a scalar.
  have h_germ : germ.rangeRestrict ((rightDeriv ε E).casimirK 1 f) =
      (l.casimirValue : ℂ) • germ.rangeRestrict f := by
    rw [casimirValue_eq_casimirKValue_paramAddRho hl,
      ← highest.casimirK_eq_smul (hg := hl.neg.signs_one), casimirK_one_adTwist]
    simp [GlModule.casimir, hσ]
  exact congrArg (fun v : germ.range ↦ v.val.value) h_germ

/-- Let `l = 2λ` be a parameter of gap `h`: its entries are distinct and congruent to `card n - 1`
mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. Then the Casimir operator Ω = Σ_{a,b} E_ab E_ba
of gl_n, acting on smooth functions on U(diag ε) by complexified right derivatives, satisfies
Ωc_λ = (|λ|² − |ρ|²) c_λ. Here c_λ is `HCParam.dsCoeffSmooth l`, ρ is the half sum of the roots
positive for `l`, and the eigenvalue is `HCParam.casimirValue l`. The operator
`New.GlModule.casimirK` sums over the pairs with equal signs; for the constant sign vector 1 these
are all pairs, so `casimirK 1` is Ω.

This proves the Casimir eigenvalue formula of Harish-Chandra's discrete series in the case of the
explicit function c_λ on U(p,q) (Flensted-Jensen's function), for any gap. -/
theorem casimir_dsCoeffSmooth [DecidableEq n] {l : HCParam (n := n) ε} [hl : l.HasGap h] :
    (rightDeriv ε ℂ).casimirK 1 l.dsCoeffSmooth = (l.casimirValue : ℂ) • l.dsCoeffSmooth := by
  -- Near `g`, `l.dsCoeffSmooth` is the average over `k` of the integrand `Φ · k` of
  -- `flenstedJensen`, with the block diagonal factor frozen at `blockDiagPart ε g`. For fixed
  -- `k` the germ of `Φ · k` is a lowest weight vector in the basis `k E_ij k⁻¹`.
  ext g
  let Φ (x : Matrix n n ℂ) (k : maxCompactU ε) : ℂ :=
    weightMinors l.lowestKType (blockDiagPart ε g * k) *
      starRingEnd ℂ (weightMinors l.lowestKType k) /
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * ((blockDiagPart ε g)⁻¹ * x) * k)
  -- Near `g`, `Φ` is given by an analytic map `F₀` into `C(K, ℂ)`, so by a globally smooth `F`.
  obtain ⟨F₀, F₀_an, F₀_eq⟩ : DiscreteSeries.IsAnalyticFamily Φ g :=
    isAnalyticFamily_flenstedJensen l analyticAt_const (isAccretive_blockDiagPart_inv_mul g).2
  obtain ⟨F, F_smooth, F_eq⟩ := exists_contDiff_eventuallyEq F₀_an.restrictScalars.contDiffAt
  have F_Φ : ∀ᶠ x : Matrix n n ℂ in nhds (g : Matrix n n ℂ), F x = Φ x := by
    filter_upwards [F₀_eq, F_eq] with x hx₀ hx using by rw [hx, hx₀]
  have near : ∀ᶠ y : USign ε in nhds g, (∀ᶠ x in nhds (y : Matrix n n ℂ), F x = Φ x) ∧
      AnalyticAt ℂ F y ∧ ((blockDiagPart ε g)⁻¹ * y).IsAccretive :=
    continuous_mat.tendsto g <| F_Φ.eventually_nhds.and <|
      (F₀_an.congr F_eq.symm).eventually_analyticAt.and <|
        eventually_isAccretive_inv_mul (isAccretive_blockDiagPart_inv_mul g).2
  -- `f` is the restriction of `F` to the group.
  let f : SmoothU ε C(maxCompactU ε, ℂ) := ⟨fun y : USign ε ↦ F y, ⟨F, F_smooth⟩, rfl⟩
  have f_eigen :
      ((rightDeriv ε C(_, ℂ)).casimirK 1 f).val g = (l.casimirValue : ℂ) • f.val g := by
    ext k
    refine apply_casimirK_rightDeriv_of_lowest_weight hl f (evalCLM ℂ k) k g fun i j hij ↦ ?_
    filter_upwards [near] with y ⟨hy, y_an, y_acc⟩
    rw [rightDeriv_apply_eq_of_hasFDerivAt (f := f) y_an.differentiableAt.hasFDerivAt fun _ ↦ rfl]
    exact fderiv_flenstedJensen_integrand_single hl k (hy.mono fun x hx ↦ congrFun hx k)
      y_an.differentiableAt y_acc hij
  -- `L` is the normalised integral over `K`; it commutes with right derivatives.
  obtain ⟨L, psi_eq⟩ : ∃ L : C(maxCompactU ε, ℂ) →L[ℂ] ℂ,
      l.dsCoeffSmooth.val =ᶠ[nhds g] L ∘ f.val := by
    refine ⟨l.lowestKType.kTypeNormSq⁻¹ • strongIntegral (haarK ε) (evalCLM ℂ), ?_⟩
    filter_upwards [near] with y ⟨hy, _, y_acc⟩
    simp [f, Φ, strongIntegral_eval, hy.self_of_nhds,
      dsCoeff_eq_flenstedJensen hl (blockDiagPart_mem g), y_acc, flenstedJensen, field]
  -- Right derivatives are local and commute with `L`.
  have h_casimir : ((rightDeriv ε ℂ).casimirK 1 l.dsCoeffSmooth).val g =
      L (((rightDeriv ε C(_, ℂ)).casimirK 1 f).val g) := by
    simp [GlModule.casimir, fun X Y : Matrix n n ℂ ↦ (rightDeriv_comp_clm (X := X) L
      (rightDeriv_comp_clm (X := Y) L psi_eq)).eq_of_nhds]
  rw [h_casimir, f_eigen, map_smul, SetLike.val_smul, Pi.smul_apply, psi_eq.eq_of_nhds,
    Function.comp_apply]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- If E_cc acts on v by the scalar m, then it acts on E_ab v by m + (e_a − e_b)_c. -/
theorem GlModule.E_self_E_apply_eq_smul {c : n} {m : ℂ} {v : H} (hv : ρ.E c c v = m • v) (a b : n) :
    ρ.E c c (ρ.E a b v) = (m + (Pi.single a 1 - Pi.single b 1 : n → ℂ) c) • ρ.E a b v := by
  -- Commute `E c c` past `E a b`; both terms of the commutator are multiples of `E a b`.
  have h_left : (if c = a then ρ.E c b else 0) v = (Pi.single a 1 : n → ℂ) c • ρ.E a b v := by
    by_cases hca : c = a <;> simp [hca]
  have h_right : (if b = c then ρ.E a c else 0) v = (Pi.single b 1 : n → ℂ) c • ρ.E a b v := by
    by_cases hcb : c = b <;> simp [hcb, eq_comm (a := b)]
  rw [E_apply_E_apply, hv, map_smul, h_left, h_right, add_smul, Pi.sub_apply, sub_smul]

/-- A nonzero finite-dimensional subspace stable under 𝔨 contains a nonzero weight vector that is
killed by the compact raising operators. -/
theorem HCParam.exists_highest_vector (W : Submodule ℂ H) [Module.Finite ℂ W] (hW_ne : W ≠ ⊥)
    (hW_stable : ∀ a b : n, ε a = ε b → W ∈ (ρ.E a b).invtSubmodule) :
    ∃ μ : n → ℂ, ∃ v ∈ W, v ≠ 0 ∧
      -- `v` has weight `μ`, and the compact raising operators kill it
      (∀ a : n, ρ.E a a v = μ a • v) ∧ ρ.IsCompactPrimitive l v := by
  -- The weights of `W` form a finite nonempty set `S`. Take `μ` in `S` with the largest pairing
  -- with `l`: a raising operator would send a weight vector to a weight with a larger pairing.
  let S : Set (n → ℂ) := {μ | ∃ v ∈ W, v ≠ 0 ∧ ∀ a, ρ.E a a v = μ a • v}
  have h_fin : S.Finite := by
    refine (Set.Finite.pi' fun a ↦ finite_hasEigenvalue (restrict _ (hW_stable a a rfl))).subset ?_
    rintro μ ⟨v, hv, hv0, hμ⟩ a
    exact hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩)
      ⟨mem_eigenspace_iff.2 (Subtype.ext (hμ a)), by simpa⟩
  have h_ne : S.Nonempty := by
    -- The diagonal operators commute, so they have a common eigenvector in `W`.
    have h_comm (a b : n) (v : H) (_ : v ∈ W) : ρ.E a a (ρ.E b b v) = ρ.E b b (ρ.E a a v) := by
      rw [E_apply_E_apply]
      by_cases hab : a = b <;> simp [hab, eq_comm (a := b)]
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW_ne
    exact (exists_eigenvector_of_commute _ (fun a ↦ hW_stable a a rfl) h_comm bot_ne_top).imp
      fun _ ⟨_, hv⟩ ↦ hv
  obtain ⟨μ, ⟨v, hv, hv0, hμ⟩, h_max⟩ :=
    S.exists_max_image (fun μ : n → ℂ ↦ ((↑) ∘ l ⬝ᵥ μ).re) h_fin h_ne
  refine ⟨μ, v, hv, hv0, hμ, fun a b hab hlt ↦ by_contra fun h_raise ↦ ?_⟩
  -- A nonzero `ρ.E a b v` has weight `μ + e_a - e_b`, whose pairing is larger by `l a - l b > 0`.
  have h_mem : μ + (single a 1 - single b 1) ∈ S :=
    ⟨ρ.E a b v, hW_stable a b hab hv, h_raise, fun c ↦ E_self_E_apply_eq_smul (hμ c) a b⟩
  exact (h_max _ h_mem).not_gt (by simpa)

/-- Let x be a K-highest vector of weight ν. The word w, a product of operators E_ab, sends x to a
vector of weight `wordWeight ν w`. -/
theorem HCParam.IsKHighest.E_self_word_eq_smul (hx : l.IsKHighest ρ ν x) (w : List (n × n))
    (a : n) :
    ρ.E a a (ρ.word w x) = (wordWeight ν w a : ℂ) • ρ.word w x := by
  induction w with
  | nil => simpa [word, wordWeight] using hx.1 a
  | cons p w ih =>
    obtain ⟨c, d⟩ := p
    have h_wt : (wordWeight ν ((c, d) :: w) a : ℂ) =
        wordWeight ν w a + (Pi.single c 1 - Pi.single d 1 : n → ℂ) a := by
      simp [wordWeight, Pi.single_apply]
    rw [show ρ.word ((c, d) :: w) x = ρ.E c d (ρ.word w x) by simp [word], h_wt]
    exact E_self_E_apply_eq_smul ih c d

/-- Let l be a parameter of some gap (`New.HCParam.HasGap`) and x K-highest of weight ν. Let the
subspace T be stable under the compact lowering operators (E_ab with ε_a = ε_b and l_a < l_b) and
contain wx for all words w of length ≤ s in the E_ab. Then T contains the step M_s of
`New.GlModule.filtration`. -/
theorem HCParam.IsKHighest.filtration_le_of_word_mem (hx : l.IsKHighest ρ ν x) [hg : l.HasGap g]
    (T : Submodule ℂ H) (hT : ∀ a b : n, ε a = ε b → l a < l b → T ∈ (ρ.E a b).invtSubmodule)
    (h_words : ∀ w : List (n × n), w.length ≤ s → ρ.word w x ∈ T) :
    ρ.filtration ε x s ≤ T := by
  let IsStable (U : Submodule ℂ H) : Prop :=
    ∀ a b : n, ε a = ε b → l a < l b → U ∈ (ρ.E a b).invtSubmodule
  -- Stability passes from `U` to the space `preimage r U` of the `y` with `ρ.E c d y ∈ U` for all
  -- `(c, d)` whose signs lie in `r`: commute the lowering operator past `ρ.E c d`; the matrix units
  -- in the commutator have the same pair of signs as `(c, d)`.
  let preimage (r : Set (ℤˣ × ℤˣ)) (U : Submodule ℂ H) : Submodule ℂ H :=
    (pi (Prod.map ε ε ⁻¹' r) fun _ ↦ U).comap (.pi ρ.E.uncurry)
  have mem_preimage (r : Set (ℤˣ × ℤˣ)) (U : Submodule ℂ H) (y : H) :
      y ∈ preimage r U ↔ ∀ c d : n, (ε c, ε d) ∈ r → ρ.E c d y ∈ U := by simp [preimage]
  have isStable_preimage (r : Set (ℤˣ × ℤˣ)) {U : Submodule ℂ H} (hU : IsStable U) :
      IsStable (preimage r U) := fun a b hab hlt y hy ↦ by
    have hy_mem : ∀ c d : n, (ε c, ε d) ∈ r → ρ.E c d y ∈ U := (mem_preimage r U y).1 hy
    refine (mem_preimage r U _).2 fun c d hcd ↦ ?_
    rw [E_apply_E_apply]
    refine add_mem (hU a b hab hlt (hy_mem c d hcd)) (sub_mem ?_ ?_)
    · split_ifs with hda
      exacts [hy_mem c b (by rwa [← hab, ← hda]), U.zero_mem]
    · split_ifs with hbc
      exacts [hy_mem a d (by rwa [hab, hbc]), U.zero_mem]
  induction s generalizing T with
  | zero =>
    -- The least stable subspace `T₀` that contains `x` lies in `T` and is stable under `𝔨`.
    let T₀ : Submodule ℂ H := sInf {U | IsStable U ∧ x ∈ U}
    have h_le : T₀ ≤ T := sInf_le ⟨hT, by simpa [word] using h_words []⟩
    refine sInf_le_of_le ⟨by simp [T₀], fun a b hab y hy ↦ ?_⟩ h_le
    refine mem_sInf.2 fun U ⟨hU, hxU⟩ ↦ ?_
    -- `𝔨` maps `x` into `U`: lowering operators by stability, diagonal ones to a multiple of `x`,
    -- raising ones to zero.
    obtain ⟨hx_wt, hx_raise⟩ := hx
    have hx_preimage : x ∈ preimage (.diagonal _) U := by
      refine (mem_preimage _ U x).2 fun c d (hcd : ε c = ε d) ↦ ?_
      rcases lt_trichotomy (l c) (l d) with h_lower | h_eq | h_upper
      · exact hU c d hcd h_lower hxU
      · obtain rfl : c = d := hg.injective h_eq
        simpa [hx_wt c] using U.smul_mem _ hxU
      · simp [hx_raise c d hcd h_upper]
    exact (mem_preimage _ U y).1 (mem_sInf.1 hy _ ⟨isStable_preimage _ hU, hx_preimage⟩) a b hab
  | succ s ih =>
    refine sup_le (ih T hT fun w hw ↦ h_words w (by omega)) (iSup₂_le fun a b ↦ ?_)
    -- Prefixing one letter to a word of length at most `s` gives a word of length at most `s + 1`.
    have h_le : ρ.filtration ε x s ≤ preimage ⊤ T := ih _ (isStable_preimage ⊤ hT) fun w hw ↦
      (mem_preimage ⊤ T _).2 fun c d _ ↦ h_words ((c, d) :: w) (by simpa)
    exact map_le_iff_le_comap.2 fun y hy ↦ (mem_preimage ⊤ T y).1 (h_le hy) a b trivial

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

/-- A bound for `Ω_K` on the highest vectors holds on all vectors. Let the inner product be
invariant under 𝔲(diag ε), with Casimir Ω ≥ κ_λ (`New.IsUnitaryCasimirGe l ρ`; only the invariance
is used). Let `l` be a parameter of some gap and `x` be `K`-highest of weight `ν`. Let `U ≤ M_s` be
finite-dimensional and stable under `𝔨`, where `M_0 = U(𝔨)x` and `M_{s+1} = M_s + ∑ E_ab M_s`. Let
`J` be a family with `∑ ⟪J_i u, J_i v⟫ = ⟪u, D v⟫` for some `D` commuting with `𝔨`
(`New.IsKInvariantForm`). Write `c_K(μ) = New.HCParam.casimirKValue l μ`. Suppose that
`β ≤ α c_K(μ)` for every word `w` of length at most `s` such that some `K`-highest `z ∈ U` of weight
`μ` is not orthogonal to `w x`, where `μ` is the weight of `w x`. Then
`β ∑ ‖J_i y‖² ≤ α Re ∑ ⟪J_i y, J_i Ω_K y⟫` for `y ∈ U`. -/
theorem HCParam.IsKHighest.casimirK_bound_of_highest (hx : l.IsKHighest ρ ν x)
    (hρ : IsUnitaryCasimirGe l ρ) [hg : l.HasGap A] (α β : ℝ) {U : Submodule ℂ H}
    (hU_le : U ≤ ρ.filtration ε x s) [Module.Finite ℂ U]
    (hU_stable : ∀ a b : n, ε a = ε b → U ∈ (ρ.E a b).invtSubmodule) (hJ : IsKInvariantForm ε ρ J)
    (hy : y ∈ U) (h_bound : ∀ w : List (n × n),
      (∃ z ∈ U, l.IsKHighest ρ (wordWeight ν w) z ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0) →
      w.length ≤ s → β ≤ α * l.casimirKValue (wordWeight ν w)) :
    β * ∑ i : I, ‖J i y‖ ^ 2 ≤ α * re (∑ i : I, ⟪J i y, J i (ρ.casimirK ε y)⟫_ℂ) := by
  -- Write `∑ ⟪J_i u, J_i v⟫ = ⟪u, D v⟫`. It is enough that the compression `B` to `U` of
  -- `T = α D Ω_K - β D` is positive. Each eigenspace of `B` is `𝔨`-stable, so it contains a highest
  -- vector, and on that vector `h_bound` shows that the eigenvalue is nonnegative.
  have ⟨D, hD_comm, hD_form⟩ := hJ
  let T : End ℂ H := α • D * ρ.casimirK ε - β • D
  let B : End ℂ U := U.orthogonalProjectionOnto.1 ∘ₗ T.domRestrict U
  have hB_symm : B.IsSymmetric :=
    fun _ ↦ by simp [B, T, ← inner_conj_symm (D _), ← hD_form, hJ.sum_inner_casimirK hρ]
  suffices h_nonneg : ∀ e : ℝ, HasEigenvalue B e → 0 ≤ e by
    -- In an eigenvector basis `B` is a diagonal matrix with nonnegative entries.
    have hB_pos : B.IsPositive := by
      simpa [← B.posSemidef_toMatrix_iff (hB_symm.eigenvectorBasis rfl),
        hB_symm.toMatrix_eigenvectorBasis] using
        fun t ↦ h_nonneg _ (hB_symm.hasEigenvalue_eigenvalues rfl t)
    simpa [B, T, ← hD_form, sq] using hB_pos.re_inner_nonneg_right ⟨y, hy⟩
  intro e h_eigenvalue
  -- The eigenspace `W` of `B` for `e`: the `z ∈ U` with `T z - e z` orthogonal to `U`.
  let W : Submodule ℂ H := U ⊓ Uᗮ.comap (T - (e : ℂ) • 1)
  have hW_ne : W ≠ ⊥ := fun hW ↦ h_eigenvalue <| eq_bot_iff.2 fun u ↦ by
    simpa [W, B, ← orthogonalProjectionOnto_eq_zero_iff, sub_eq_zero] using hW.le (x := u)
  -- `W` is `𝔨`-stable: `ρ.E a b` commutes with `T`, and its adjoint `ρ.E b a` preserves `U`.
  have hW_stable (a b : n) (hab : ε a = ε b) : W ∈ (ρ.E a b).invtSubmodule := by
    refine fun z ⟨hzU, hz_orth⟩ ↦ ⟨hU_stable a b hab hzU, fun u hu ↦ ?_⟩
    simpa [T, hρ.inner_E_left, ← End.mul_apply, (hD_comm ..).eq, hab,
      ((hD_comm ..).mul_right (commute_E_casimirK ..)).eq] using
      hz_orth (ρ.E b a u) (hU_stable b a hab.symm hu)
  have : FiniteDimensional ℂ W := finiteDimensional_of_le inf_le_left
  obtain ⟨μ, z, ⟨hzU, hz_orth⟩, hz_ne, hz_wt, hz_high⟩ := l.exists_highest_vector W hW_ne hW_stable
  -- `z` is not orthogonal to all words of length `≤ s`: the orthogonal complement of `z` is stable
  -- under the compact lowering operators, whose adjoints kill `z`, so it would contain
  -- `ρ.filtration ε x s`, hence `z`.
  obtain ⟨w, hw_len, hw_ne⟩ : ∃ w, w.length ≤ s ∧ ⟪ρ.word w x, z⟫_ℂ ≠ 0 := by
    by_contra! h_orth
    have h_stable (a b : n) (hab : ε a = ε b) (hlt : l a < l b) :
        (innerSLFlip ℂ z).ker ∈ (ρ.E a b).invtSubmodule := fun v _ ↦ by
      simp [hρ.inner_E_left, hz_high b a hab.symm hlt]
    exact inner_self_ne_zero.2 hz_ne
      (hx.filtration_le_of_word_mem (innerSLFlip ℂ z).ker h_stable h_orth (hU_le hzU))
  -- As `ρ.E a a` is self-adjoint, `z` has the weight of that word.
  have hz : l.IsKHighest ρ (wordWeight ν w) z := by
    have h_weight (a : n) : (wordWeight ν w a : ℂ) = μ a := by
      have h_selfAdj : ⟪ρ.E a a (ρ.word w x), z⟫_ℂ = ⟪ρ.word w x, ρ.E a a z⟫_ℂ := by
        simp [hρ.inner_E_left a a]
      rw [hx.E_self_word_eq_smul, hz_wt a, inner_smul_left, inner_smul_right] at h_selfAdj
      simpa [hw_ne] using h_selfAdj
    exact ⟨fun a ↦ by rw [h_weight, hz_wt a], hz_high⟩
  -- Pair `T z - e z` with `z`, on which `Ω_K` acts by the scalar `c_K` of its weight.
  have h_pair : ⟪z, T z - (e : ℂ) • z⟫_ℂ = 0 := hz_orth z hzU
  have h_scalar :
      e * (‖z‖ * ‖z‖) = (α * l.casimirKValue (wordWeight ν w) - β) * ∑ i, ‖J i z‖ * ‖J i z‖ := by
    simpa [T, hz.casimirK_eq_smul, sq, ← hD_form, sub_eq_zero, sub_mul, mul_assoc,
      mul_left_comm α, eq_comm (a := e * _)] using congrArg re h_pair
  refine nonneg_of_mul_nonneg_left ?_ (by positivity : 0 < ‖z‖ * ‖z‖)
  rw [h_scalar]
  exact mul_nonneg (sub_nonneg.2 (h_bound w ⟨z, hzU, hz, hw_ne⟩ hw_len)) (by positivity)

end FiltrationNormBound

end New

/-!
## Growth of Ω_K along the filtration

A large gap of the parameter (`New.HCParam.HasLargeGap`: the gap is at least `gapThreshold n A`) is
assumed where the growth is proved.

* `New.IsDetectingFamily`: a finite family of operators that kills `M_kᗮ`, detects step `k` of the
  filtration, and bounds `Ω_K` from below by `c_K(Λ) + 2 k`.
-/

/-!
## Analytic vectors and adjoints for invariant forms

The vanishing of coefficient maps on highest vectors, and links between a representation `ϖ` of
`New.USign ε`, the unitary group of `diag ε`, and the `gl n`-module `ρ` that is its derivative
along `ι` (`New.IsDerivedAction`).

* `New.IsDerivedAction.isCoeffMap`: `g ↦ φ ∘ ϖ g ∘ ι` is a coefficient map for each continuous
  linear `φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsIsometricSMulGpPadicAlgCl _root_.GRHReadable.New.instIsIsometricSMulGpPadicComplex _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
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

section RegularRepL2

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ContinuousLinearMap _root_.LinearIsometry

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The action of U(diag ε) by right translation on the space of complex-valued L² functions on
U(diag ε), as a homomorphism to bounded operators. -/
noncomputable def New.rightRegularL2 :
    USign ε →* (USign ε →₂[volume] ℂ) →L[ℂ] USign ε →₂[volume] ℂ where
  -- Mathlib's action of `(USign ε)ᵐᵒᵖᵈᵐᵃ` on `L²`, as a bounded operator.
  toFun x := (DomMulAct.mk ∘ MulOpposite.op) x • 1
  map_one' := by simp
  map_mul' x y := ContinuousLinearMap.ext fun f ↦
    (inferInstance : MulAction (USign ε)ᵐᵒᵖᵈᵐᵃ _).mul_smul ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ f

/-- Right translation on L²(U(diag ε)) is a unitary representation: it is strongly continuous, the
inner product is a hermitian, positive definite invariant form, and the operator norms are bounded
(growth exponent `A = 0`). -/
theorem New.isUnitaryRep_rightRegularL2 :
    IsUnitaryRep (A := 0) (rightRegularL2 (ε := ε)) (innerSL ℂ) := by
  -- Strong continuity: `g ↦ (· * g)` is continuous into the continuous self-maps of the group.
  let translate : C(USign ε, C(USign ε, USign ε)) :=
    .curry ⟨fun p ↦ p.2 * p.1, continuous_snd.mul continuous_fst⟩
  have h_norm (g : USign ε) (f : USign ε →₂[volume] ℂ) : ‖rightRegularL2 g f‖ = ‖f‖ := by
    simp [rightRegularL2]
  exact
    { continuous f := continuous_const.compMeasurePreservingLp translate.2 _ (by simp)
      invariant g := inner_map_map ⟨(rightRegularL2 g).toLinearMap, h_norm g⟩
      conj_symm := by simp
      pos := by simp [sq]
      growth := ⟨1, by simp [h_norm, opNorm_le_iff]⟩ }

end RegularRepL2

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

/-- The gl_n-module structure on U(𝔤)c_λ obtained by restricting the action by right derivatives
on smooth functions. -/
def HCParam.dsAction : GlModule n l.DsModule := (rightDeriv ε ℂ).generatedModule l.dsCoeffSmooth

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
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockDualPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `P ≠ 0` be termwise harmonic for both sides, and `K`-highest of weight `ν` for the rows and
of weight `ν'` for the columns of `T`. Then it is so for `T.swap`, with the parameters `l`, `l'`
and the weights `ν`, `ν'` exchanged. -/
theorem FockDualPair.IsJointHighest.swap [Fintype ι]
    {l' : HCParam ε'} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    {ν : R → ℤ} {ν' : C → ℤ} (hP : T.IsJointHighest l l' P ν ν') :
    T.swap.IsJointHighest l' l P ν' ν where
  ne_zero := hP.ne_zero
  isKHighest_cols := by simpa only [T.swap_swap] using hP.isKHighest_rows
  isTermwiseHarmonic := hP.isTermwiseHarmonic_swap
  isKHighest_rows := hP.isKHighest_cols
  isTermwiseHarmonic_swap := by simpa only [T.swap_swap] using hP.isTermwiseHarmonic

/-- Let `T` be a dual pair in Fock space with sign `σ`. A joint harmonic `P` of `T` for `l`, `l'` is
a joint harmonic of `T.swap` for `l'`, `l`, where `T.swap` exchanges rows and columns, replaces `σ`
by `-σ` and swaps `γ`, `γ'`. Here a joint harmonic for matching parameters is a nonzero polynomial
that is `K`-highest of the lowest `K`-type weights for the row and column actions, and that has no
monomial with two variables of one column from rows of opposite signs, or of one row from columns of
opposite signs. -/
theorem IsJointHarmonic.swap [Fintype ι] {l' : HCParam ε'} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    (hP : IsJointHarmonic T l l' P) : IsJointHarmonic T.swap l' l P :=
  ⟨hP.toIsMatch.swap, hP.isJointHighest.swap⟩

namespace Fischer

/-! ### Degree filtration and vanishing of the Laplacians -/

/-- Let `P` be `K`-highest of weight `ν` for the action `T.oscRows` on rows: each `E r r` acts on it
by `ν r`, and the compact raising operators of `l` kill it. Suppose that no nonzero Laplacian
`T.fockLaplacian a b P` with `ε a ≠ ε b` is `K`-highest of weight
`ν + Pi.single a 1 - Pi.single b 1`. Then `P` is row harmonic: all these Laplacians are zero. The
reason is that they form a tensor operator, so an extremal nonzero one would be highest. -/
theorem isLaplaceHarmonic_of_isKHighest {ν : R → ℤ} {l : HCParam ε} {P : MvPolynomial ι ℂ}
    (hP : l.IsKHighest T.oscRows ν P)
    (h_zero : ∀ a b : R, ε a ≠ ε b →
      l.IsKHighest T.oscRows (ν + single a 1 - single b 1) (T.fockLaplacian a b P) →
      T.fockLaplacian a b P = 0) :
    T.IsLaplaceHarmonic P := by
  classical
  -- The compact `E x z` act on the family `T.fockLaplacian a b` as on matrix units, by the
  -- canonical commutation relations.
  have h_comm (x z a b : R) (h : ε x = ε z) :
      T.oscRows.E x z (T.fockLaplacian a b P) = T.fockLaplacian a b (T.oscRows.E x z P) +
        (if z = a then T.fockLaplacian x b P else 0) -
          if b = x then T.fockLaplacian a z P else 0 := by
    simp +contextual [oscRows_E, oscRowsUnit, fockLaplacian, pairSign, h, glOp, raiseOp_comm,
      lowerOp_comm, lowerOp_raiseOp, -zsmul_eq_mul, apply_ite (raiseOp ..),
      apply_ite (lowerOp ..), sum_comm (t := univ), ite_and, sum_add_distrib, DFunLike.ite_apply]
    abel
  -- Induction on `l b - l a`.
  suffices h_all : ∀ p : R × R, ε p.1 ≠ ε p.2 → T.fockLaplacian p.1 p.2 P = 0 from
    fun a b ↦ h_all (a, b)
  refine Finite.int_weight_induction (fun p ↦ l p.2 - l p.1) fun ⟨a, b⟩ ih hab ↦ ?_
  replace ih (a' b' : R) (h : l b' - l a' < l b - l a) (h_ne : ε a' ≠ ε b') :
      T.fockLaplacian a' b' P = 0 :=
    ih (a', b') h h_ne
  obtain ⟨h_weight, h_raise⟩ := hP
  -- A raising `E x z` kills `P`, and its commutator with `T.fockLaplacian a b` involves only
  -- `T.fockLaplacian x b` with `l a < l x` and `T.fockLaplacian a z` with `l z < l b`. So
  -- `T.fockLaplacian a b P` is a highest vector.
  refine h_zero a b hab ⟨fun x ↦ ?_, fun x z hxz h_lt ↦ ?_⟩
  · rw [h_comm x x a b rfl, h_weight]
    simp only [map_smul, Pi.add_apply, Pi.sub_apply, single_apply, eq_comm (a := b)]
    split_ifs <;> simp_all [add_smul, sub_smul]
  · rw [h_comm x z a b hxz, h_raise x z hxz h_lt]
    grind

/-- Let `ε a = ε b`. If the compact matrix unit `E b a` of the row action maps `N` into `G`, then
`E a b` maps `perpInDegree j G` (the orthogonal complement of `G` in degree at most `j`) into
`perpInDegree j N`. -/
theorem mapsTo_perpInDegree {a : R} {N G : Submodule ℂ (MvPolynomial ι ℂ)} {j : ℤ} {b : R}
    (hab : ε a = ε b) (hN : N ≤ G.comap (T.oscRows.E b a)) :
    Set.MapsTo (T.oscRows.E a b) (perpInDegree j G) (perpInDegree j N) := by
  -- For `ε a = ε b` the matrix units preserve the degree, and `E b a` is adjoint to `E a b`.
  have h_deg {a b : R} {z : MvPolynomial ι ℂ} (hab : ε a = ε b) (hz : z ∈ polyDegreeLE j) :
      T.oscRows.E a b z ∈ polyDegreeLE j := by
    have h_sum : ∑ c, glOp T.indexSign (T.varEquiv (a, c)) (T.varEquiv (b, c)) z ∈ polyDegreeLE j :=
      sum_mem fun c _ ↦ glOp_mem_polyDegreeLE hz (by simp [pairSign, hab])
    simp [oscRows_E, oscRowsUnit, hab, ← cast_smul_eq_zsmul ℂ, DFunLike.ite_apply,
      -FockDualPair.indexSign]
    grind [smul_mem, add_mem]
  have h_adj (y z : MvPolynomial ι ℂ) : ⟪z, T.oscRows.E a b y⟫_ℂ = ⟪T.oscRows.E b a z, y⟫_ℂ := by
    obtain rfl | h_ne := eq_or_ne a b <;>
      simp [oscRows_E_eq_polarisation_sub, polarisation, *, Ne.symm, mul_comm, pairSign]
  intro y ⟨hy_perp, hy_deg⟩
  refine ⟨fun z ⟨hz_deg, hz_mem⟩ ↦ ?_, h_deg hab hy_deg⟩
  rw [h_adj, hy_perp _ ⟨h_deg hab.symm hz_deg, hN hz_mem⟩]

end Fischer

end

end FischerDecomposition

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.CasimirComparison
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Casimir elements of an oscillator pair

An oscillator pair is given by a `FockDualPair` `T` with `n = card R` rows and `n' = card C`
columns; the first group acts on the rows. This file proves that, with the centres (the weights of
the twisting characters) removed, the Casimir elements of the two groups differ by the constant
`n n' (n - n') / 4`, and that for matching parameters the numbers `|u|² - |ρ|²` and `|u'|² - |ρ'|²`
differ by the same constant, where `u`, `u'` are the centred parameters, that is, the entries
shifted by the centres. By `HCParam.HasGap.casimirValue_sub_centre` these numbers are the centred
Casimir values.

The notions that the statements use:
* a parameter `l : HCParam ε` is an integer vector that stands for `l = 2λ`; `l.HasGap h` says that
  its entries are distinct, of the parity of `n - 1`, and at least `2h` apart where the signs `ε`
  differ;
* for symmetric `r`, `twoRho l r` is the sum of the roots selected by `r` that are positive for `l`,
  so `twoRho l ⊤` is `2ρ`, and `l.casimirValue` is `|λ|² - |ρ|²`;
* `T.oscRows` is the oscillator action of `gl R` on polynomials, and `T.swap` is the same pair with
  rows and columns exchanged;
* `T.centredParam l r` is `2u_r = l r - 2γ + n'` with `γ = T.rowShift` the scalar on the diagonal of
  the row action (`T.columnShift` is that of the column action `T.swap.oscRows`), and
  `IsMatch T l l'` says that `l` and `l'` have gap `500 (n + n')³`, that each row is matched with a
  column or has `|2u_r| < n - n'`, and that each column is matched with a row or has
  `|2u'_c| < n' - n`; the row `r` and the column `c` are matched if `u_r = -u'_c` and
  `T.globalSign * ε r * ε' c * 2u_r > |n - n'|`.

## Relation to the literature

Known result: the constant difference of the centred Casimir elements of the two groups of an
oscillator pair, a case of the correspondence of infinitesimal characters. Source: compare A. Paul,
First occurrence for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999), Theorem 2.11.

See also `Lib.DiscreteSeries.Theta.LocalCorrespondence`.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Fock
open _root_.Fintype (card)

section SumsOfSquares

/-- The sum `∑ (2k - c)²` over `k < d`, times `3`, in closed form. -/
theorem three_mul_sum_range_two_mul_sub_sq (c : ℤ) (d : ℕ) :
    3 * ∑ k ∈ range d, (2 * (k : ℤ) - c) ^ 2 =
      2 * d * (d - 1) * (2 * d - 1) - 6 * c * d * (d - 1) + 3 * d * c ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih]
    grind

/-- A set of `d` distinct integers of the parity of `d - 1` and of modulus below `d` is
`{1 - d, 3 - d, …, d - 1}`, so the sum of their squares is `d (d² - 1) / 3`. -/
theorem three_mul_sum_sq_of_injOn {α : Type*} (s : Finset α) (f : α → ℤ) (h_inj : Set.InjOn f s)
    (h_parity : ∀ i ∈ s, Even (f i + #s - 1)) (h_bound : ∀ i ∈ s, |f i| < #s) :
    3 * ∑ i ∈ s, f i ^ 2 = #s * (#s ^ 2 - 1) := by
  let g (k : ℕ) : ℤ := 2 * k - (#s - 1)
  have hg_inj : Function.Injective g := fun j k hjk ↦ by simpa [g] using hjk
  have h_subset : s.image f ⊆ (range #s).image g := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    obtain ⟨k, hk⟩ := h_parity i hi
    have hi_bound := abs_lt.1 (h_bound i hi)
    exact mem_image.2 ⟨k.toNat, mem_range.2 (by lia), by grind⟩
  have h_image : s.image f = (range #s).image g := eq_of_subset_of_card_le h_subset <| by
    simp [card_image_of_injective _ hg_inj, card_image_of_injOn h_inj]
  calc 3 * ∑ i ∈ s, f i ^ 2 = 3 * ∑ z ∈ s.image f, z ^ 2 := by rw [sum_image h_inj]
    _ = 3 * ∑ k ∈ range #s, g k ^ 2 := by rw [h_image, sum_image hg_inj.injOn]
    _ = #s * (#s ^ 2 - 1) := by linear_combination three_mul_sum_range_two_mul_sub_sq (#s - 1) #s

variable {n : Type} [Fintype n]

/-- For a vector `l` with distinct entries, `twoRho l ⊤ = 2ρ` is the sum of the roots positive for
`l`. The squares of its entries sum to `N (N² - 1) / 3` with `N = card n`, that is,
`|ρ|² = N (N² - 1) / 12`. -/
theorem three_mul_sum_twoRho_sq {l : n → ℤ} (hl : l.Injective) :
    3 * ∑ i : n, twoRho l ⊤ i ^ 2 = card n * (card n ^ 2 - 1) := by
  classical
  have h_count (i : n) : (#{j | l j < l i} + #{j | l i < l j} + 1 : ℤ) = card n :=
    mod_cast card_lt_add_card_gt_add_one hl i
  have h_value (i : n) : twoRho l ⊤ i = #{j | l j < l i} - #{j | l i < l j} := by
    simp [twoRho]
  have h_inj : Function.Injective (twoRho l ⊤) := by
    intro a b hab
    obtain h | h | h := lt_trichotomy (l a) (l b)
    exacts [absurd hab (twoRho_lt_twoRho h).ne, hl h, absurd hab (twoRho_lt_twoRho h).ne']
  have h_parity (i : n) : Even (twoRho l ⊤ i + card n - 1) :=
    ⟨#{j | l j < l i}, by linear_combination h_value i - h_count i⟩
  have h_bound (i : n) : |twoRho l ⊤ i| < card n := by grind
  exact three_mul_sum_sq_of_injOn univ _ h_inj.injOn (fun i _ ↦ h_parity i) fun i _ ↦ h_bound i

/-- For a symmetric relation `r`, the entries of `twoRho l r` sum to zero. -/
theorem sum_twoRho_eq_zero (l : n → ℤ) (r : n → n → Prop) [DecidableRel r]
    (hr : ∀ i j : n, r i j → r j i) : ∑ i : n, twoRho l r i = 0 := by
  -- Both counts run over the pairs with `r`, ordered by `l`.
  simp only [twoRho, sum_sub_distrib, card_filter, Nat.cast_sum, sub_eq_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [Iff.intro (hr j i) (hr i j)]

/-- For a parameter `l = 2λ` with a gap (distinct entries of the parity of `n - 1`, those of
different signs `ε` far apart), the lowest K-type and `λ` have the same sum of entries. -/
theorem HCParam.HasGap.two_mul_sum_lowestKType {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}
    (hg : l.HasGap h) : 2 * ∑ i : n, l.lowestKType i = ∑ i : n, l i := by
  have h_noncompact : ∑ i, twoRho l (fun i j ↦ ε i ≠ ε j) i = 0 :=
    sum_twoRho_eq_zero l _ fun i j ↦ Ne.symm
  have h_compact : ∑ i, twoRho l (fun i j ↦ ε i = ε j) i = 0 :=
    sum_twoRho_eq_zero l _ fun i j ↦ Eq.symm
  simp [mul_sum, two_mul_lowestKType hg, sum_sub_distrib, sum_add_distrib, h_noncompact, h_compact]

/-- Let `l = 2λ` be a parameter with a gap (distinct entries of the parity of `n - 1`, those of
different signs far apart), with Casimir value `κ = |λ|² - |ρ|²` and lowest K-type `μ`. For any
scalar `w`, the value with the centre `w` removed, `κ - 2w ∑ μ_a + n w²`, is
`∑ (λ_a - w)² - n (n² - 1) / 12`, where `n` is the number of entries. -/
theorem HCParam.HasGap.casimirValue_sub_centre {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}
    (hg : l.HasGap h) (w : ℂ) :
    l.casimirValue - 2 * w * ∑ a : n, (l.lowestKType a : ℂ) + card n * w ^ 2 =
      ∑ a : n, (l a / 2 - w) ^ 2 - (card n * (card n ^ 2 - 1) / 12 : ℂ) := by
  have h_rho : 3 * ∑ a, (twoRho l ⊤ a : ℂ) ^ 2 = card n * (card n ^ 2 - 1) :=
    mod_cast three_mul_sum_twoRho_sq hg.injective
  have h_sum : 2 * ∑ a, (l.lowestKType a : ℂ) = ∑ a, (l a : ℂ) :=
    mod_cast hg.two_mul_sum_lowestKType
  have h_value : (l.casimirValue : ℂ) =
      (∑ a, (l a : ℂ) ^ 2 - ∑ a, (twoRho l ⊤ a : ℂ) ^ 2) / 4 := by
    simp [casimirValue, ← sum_div, sum_sub_distrib]
  have h_term (a : n) : (l a / 2 - w : ℂ) ^ 2 = (l a : ℂ) ^ 2 / 4 - w * l a + w ^ 2 := by ring
  have h_square : ∑ a, (l a / 2 - w : ℂ) ^ 2 =
      (∑ a, (l a : ℂ) ^ 2) / 4 - w * ∑ a, (l a : ℂ) + card n * w ^ 2 := by
    simp [h_term, sum_add_distrib, ← sum_div, ← mul_sum]
  rw [h_value, h_square]
  linear_combination -w * h_sum - h_rho / 12

end SumsOfSquares

section Casimir

variable {R C ι : Type} [Fintype R] [DecidableEq R] [Fintype C] {ε : R → ℤˣ} {ε' : C → ℤˣ}

omit [Fintype R] [DecidableEq R] in
/-- The centred parameters `l r - 2γ + card C` of a vector `l` with distinct entries are
distinct. -/
theorem FockDualPair.centredParam_injective (T : FockDualPair ε ε' ι) {l : HCParam ε}
    (hl : Function.Injective l) : Function.Injective (T.centredParam l) :=
  fun a b hab ↦ hl (by simpa [FockDualPair.centredParam] using hab)

/-- Let `l`, `l'` be matching parameters of the pair `T`: they have a large gap, and each row and
column is matched, with opposite centred parameters, or has a small one. Let `n' ≤ n` for
`n = card R` and `n' = card C`. The squares of the centred parameters `l r - 2 T.rowShift + n'` of
the rows and `l' c - 2 T.columnShift + n` of the columns (the rows of `T.swap`) differ in sum by
`d₀ (d₀² - 1) / 3` with `d₀ = n - n'`, the share of the unmatched rows. -/
theorem IsMatch.three_mul_sum_sq_sub_of_le {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') (h_le : card C ≤ card R) :
    3 * (∑ r : R, T.centredParam l r ^ 2 - ∑ c : C, T.swap.centredParam l' c ^ 2) =
      (card R - card C) * ((card R - card C) ^ 2 - 1) := by
  -- Every index of the smaller group is matched, with one row `m c`.
  have h_matched (c : C) : ∃ r : R, T.centredParam l r = -T.swap.centredParam l' c := by
    obtain ⟨r, h_eq, -⟩ | h_lt := hm.right c
    · exact ⟨r, h_eq⟩
    · grind [abs_nonneg]
  choose m h_opposite using h_matched
  have h_row_inj : Function.Injective (T.centredParam l) :=
    T.centredParam_injective hm.hasGap_row.injective
  have hm_inj : Function.Injective m := by
    refine fun c c' hc ↦ T.swap.centredParam_injective hm.hasGap_column.injective (neg_injective ?_)
    rw [← h_opposite c, ← h_opposite c', hc]
  -- So the larger group has `n - n'` unmatched entries.
  set free : Finset R := (univ.image m)ᶜ with h_free
  have h_card : (#free : ℤ) = card R - card C := by
    simp [h_free, card_compl, card_image_of_injective _ hm_inj, h_le]
  have h_split : ∑ r, T.centredParam l r ^ 2 =
      ∑ c, T.swap.centredParam l' c ^ 2 + ∑ r ∈ free, T.centredParam l r ^ 2 := by
    rw [← sum_add_sum_compl (univ.image m), sum_image hm_inj.injOn]
    simp only [h_opposite, neg_sq, h_free]
  -- They are distinct, of the parity of `n - n' - 1` and of modulus below `n - n'`.
  have h_small (r : R) (hr : r ∈ free) : |T.centredParam l r| < #free := by
    rw [h_card]
    refine (hm.left r).resolve_left ?_
    rintro ⟨c, hr_eq, -⟩
    have h_eq : m c = r := h_row_inj ((h_opposite c).trans hr_eq.symm)
    exact mem_compl.1 hr (mem_image.2 ⟨c, mem_univ c, h_eq⟩)
  have h_parity (r : R) (_ : r ∈ free) : Even (T.centredParam l r + #free - 1) := by
    obtain ⟨k, hk⟩ : Even (l r + card R - 1) := hm.hasGap_row.parity r
    refine ⟨k - T.rowShift, ?_⟩
    rw [h_card, FockDualPair.centredParam]
    lia
  rw [h_split, add_sub_cancel_left, ← h_card]
  exact three_mul_sum_sq_of_injOn free _ h_row_inj.injOn h_parity h_small

/-- For matching parameters `l`, `l'` of the pair `T`, the squares of the centred parameters
`l r - 2γ + n'` of the rows and `l' c - 2γ' + n` of the columns differ in sum by `d₀ (d₀² - 1) / 3`,
where `n = card R`, `n' = card C`, and `d₀ = n - n'` may have either sign. -/
theorem IsMatch.three_mul_sum_sq_sub [DecidableEq C] {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') :
    3 * (∑ r : R, T.centredParam l r ^ 2 - ∑ c : C, T.swap.centredParam l' c ^ 2) =
      (card R - card C) * ((card R - card C) ^ 2 - 1) := by
  obtain h_le | h_le := le_total (card C) (card R)
  · exact hm.three_mul_sum_sq_sub_of_le h_le
  · have h_swap : 3 * (∑ c, T.swap.centredParam l' c ^ 2 - ∑ r, T.centredParam l r ^ 2) =
        (card C - card R : ℤ) * ((card C - card R : ℤ) ^ 2 - 1) := by
      simpa only [T.swap_swap] using hm.swap.three_mul_sum_sq_sub_of_le h_le
    linear_combination -h_swap

variable [DecidableEq C] {A : Type*} [Ring A] [Algebra ℂ A]

/-- For a square array `F` in a complex algebra, adding a scalar `t` to the diagonal adds
`2t ∑ F_aa + n t²` to `∑ F_ab F_ba`, where `n = card R`. -/
theorem sum_add_scalar_mul_add_scalar (F : R → R → A) (t : ℂ) :
    ∑ a : R, ∑ b : R, (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
      ∑ a : R, ∑ b : R, F a b * F b a + (2 * t) • ∑ a : R, F a a + (card R * t ^ 2) • (1 : A) := by
  have h_term (a b : R) :
      (F a b + if a = b then t • 1 else 0) * (F b a + if b = a then t • 1 else 0) =
        F a b * F b a + if a = b then (2 * t) • F a a + t ^ 2 • (1 : A) else 0 := by
    obtain rfl | hab := eq_or_ne a b
    · simp only [ite_true, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    · simp [hab, hab.symm]
  simp only [h_term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← smul_sum, sum_const,
    card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- Normal ordering. Let `x`, `d` be arrays in a complex algebra with
`d_rc x_rc' = x_rc' d_rc + δ_cc'`. With `n = card R` and `n' = card C`, the Casimir sum of the
elements `∑ c, x_ac d_bc + (n'/2) δ_ab` is `D₄ + (n + n') D₂ + n n'² / 4`, where
`D₄ = ∑ x_ac x_bc' d_bc d_ac'` and `D₂ = ∑ x_rc d_rc`. -/
theorem sum_mul_eq_normal_order (x d : R → C → A)
    (h_comm : ∀ (r : R) (c c' : C), d r c * x r c' = x r c' * d r c + if c = c' then 1 else 0) :
    ∑ a : R, ∑ b : R, (∑ c : C, x a c * d b c + if a = b then (card C / 2 : ℂ) • 1 else 0) *
        (∑ c : C, x b c * d a c + if b = a then (card C / 2 : ℂ) • 1 else 0) =
      ∑ a : R, ∑ b : R, ∑ c : C, ∑ c' : C, x a c * x b c' * d b c * d a c' +
        (card R + card C : ℂ) • ∑ r : R, ∑ c : C, x r c * d r c +
          (card R * card C ^ 2 / 4 : ℂ) • (1 : A) := by
  -- The commutators give `n D₂`.
  have h_move (a b : R) (c c' : C) : x a c * d b c * (x b c' * d a c') =
      x a c * x b c' * d b c * d a c' + if c = c' then x a c * d a c' else 0 := by
    rw [mul_assoc, ← mul_assoc (d b c), h_comm]
    split_ifs <;> noncomm_ring
  have h_quartic : ∑ a, ∑ b, (∑ c, x a c * d b c) * ∑ c, x b c * d a c =
      ∑ a, ∑ b, ∑ c, ∑ c', x a c * x b c' * d b c * d a c' +
        (card R : ℂ) • ∑ r, ∑ c, x r c * d r c := by
    simp only [sum_mul_sum, h_move, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
      card_univ, Nat.cast_smul_eq_nsmul, smul_sum]
  -- The scalar `n'/2` gives `n' D₂` and a constant.
  rw [sum_add_scalar_mul_add_scalar fun a b ↦ ∑ c, x a c * d b c, h_quartic]
  module

/-- The Casimir element with the centre `w` removed: it is formed with `E_ab - w δ_ab` in place of
`E_ab`. -/
noncomputable def GlModule.centredCasimir {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : GlModule R M) (w : ℂ) : Module.End ℂ M :=
  ∑ a : R, ∑ b : R, (ρ.E a b - if a = b then w • 1 else 0) * (ρ.E b a - if b = a then w • 1 else 0)

/-- On a vector of weight `ν`, the Casimir element with the centre `w` removed is
`Ω - 2w ∑ ν_a + n w²`, where `n = card R`. Here `Ω = ρ.casimirK 1` is the full Casimir element
`∑ E_ab E_ba`: all signs are `1`, so every pair of indices counts. -/
theorem GlModule.centredCasimir_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : GlModule R M) (w : ℂ) {ν : R → ℤ} {v : M} (hv : ∀ a : R, ρ.E a a v = (ν a : ℂ) • v) :
    ρ.centredCasimir w v =
      ρ.casimirK 1 v - (2 * w * ∑ a : R, (ν a : ℂ)) • v + (card R * w ^ 2) • v := by
  have h_expand : ρ.centredCasimir w =
      ρ.casimirK 1 + (2 * -w) • ∑ a, ρ.E a a + (card R * (-w) ^ 2) • 1 := by
    have h_casimir : ρ.casimirK 1 = ∑ a, ∑ b, ρ.E a b * ρ.E b a := by
      simp [GlModule.casimir]
    rw [h_casimir, ← sum_add_scalar_mul_add_scalar]
    simp only [centredCasimir, sub_eq_add_neg, neg_ite, neg_zero, neg_smul]
  simp [h_expand, hv, ← sum_smul]
  module

namespace FockDualPair

variable (T : FockDualPair ε ε' ι)

/-- The centre `w` of the action on the rows: the scalar `T.rowShift` on the diagonal is `w + n'/2`.
It is the weight of the character of the determinant by which the action is twisted. -/
noncomputable def centre : ℂ := T.rowShift - card C / 2

/-- The operator `x_rc`: for the variable `T.varEquiv (r, c)` of `MvPolynomial ι ℂ` attached to the
entry `(r, c)`, multiplication by the variable where its sign `T.indexSign` is `+`, minus the
derivative where it is `-`. -/
noncomputable abbrev raise (r : R) (c : C) : Module.End ℂ (MvPolynomial ι ℂ) :=
  raiseOp T.indexSign (T.varEquiv (r, c))

/-- The operator `d_rc`: for the variable `T.varEquiv (r, c)` of `MvPolynomial ι ℂ` attached to the
entry `(r, c)`, the derivative where the sign `T.indexSign` of the variable is `+`, multiplication
by the variable where it is `-`. -/
noncomputable abbrev lower (r : R) (c : C) : Module.End ℂ (MvPolynomial ι ℂ) :=
  lowerOp T.indexSign (T.varEquiv (r, c))

/-- The operator `D₄ = ∑ x_ac x_bc' d_bc d_ac'` of a Fock dual pair, over all rows `a`, `b` and
columns `c`, `c'`. -/
noncomputable def quarticOp : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ a : R, ∑ b : R, ∑ c : C, ∑ c' : C, T.raise a c * T.raise b c' * T.lower b c * T.lower a c'

/-- The operator `D₂ = ∑ x_rc d_rc` of a Fock dual pair, over all rows `r` and columns `c`. -/
noncomputable def quadraticOp : Module.End ℂ (MvPolynomial ι ℂ) :=
  ∑ r : R, ∑ c : C, T.raise r c * T.lower r c

omit [Fintype R] [Fintype C] in
/-- The canonical commutation relation `d_rc x_r'c' = x_r'c' d_rc + δ_rr' δ_cc'` of the operators
`T.lower` and `T.raise`. -/
theorem lower_mul_raise (r r' : R) (c c' : C) : T.lower r c * T.raise r' c' =
    T.raise r' c' * T.lower r c + if r = r' ∧ c = c' then 1 else 0 := by
  classical
  refine LinearMap.ext fun P ↦ ?_
  split_ifs with h <;> simp_all [lowerOp_raiseOp]

omit [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
theorem lower_mul_lower (r r' : R) (c c' : C) :
    T.lower r c * T.lower r' c' = T.lower r' c' * T.lower r c := by
  classical
  exact LinearMap.ext fun P ↦ lowerOp_comm T.indexSign _ _ P

omit [DecidableEq R] [DecidableEq C] in
/-- `D₄` summed first over the columns: since the `d_rc` commute, the last two factors may be
exchanged. -/
theorem sum_columns_eq_quarticOp :
    ∑ c : C, ∑ c' : C, ∑ a : R, ∑ b : R,
      T.raise a c * T.raise b c' * T.lower a c' * T.lower b c = T.quarticOp := by
  calc
    _ = ∑ p : C × C, ∑ q : R × R,
          T.raise q.1 p.1 * T.raise q.2 p.2 * T.lower q.2 p.1 * T.lower q.1 p.2 := by
      simp only [Fintype.sum_prod_type, mul_assoc, T.lower_mul_lower]
    _ = ∑ q : R × R, ∑ p : C × C,
          T.raise q.1 p.1 * T.raise q.2 p.2 * T.lower q.2 p.1 * T.lower q.1 p.2 := sum_comm
    _ = T.quarticOp := by simp only [quarticOp, Fintype.sum_prod_type]

/-- For signs `δ` and a sign `s` (read in `ℂ`), the factor that is `1` if `δ a = δ b` and `s`
otherwise, times the same factor for `(b, a)`, is `1`. So these factors drop out of a Casimir
element. -/
theorem sign_mul_sign {n : Type*} (δ : n → ℤˣ) (s : ℤˣ) (a b : n) :
    (if δ a = δ b then 1 else s : ℂ) * (if δ b = δ a then 1 else s : ℂ) = 1 := by
  obtain hab | hab := eq_or_ne (δ a) (δ b)
  · simp [hab]
  · rw [ite_eq_right hab, ite_eq_right hab.symm, ← Int.cast_mul, Int.units_coe_mul_self,
      Int.cast_one]

/-- The row action of the matrix unit `(a, b)` less `T.centre = T.rowShift - n'/2` on the diagonal
is `∑ c, x_ac d_bc + (n'/2) δ_ab`, times the sign `T.globalSign` of the pair where the signs `ε a`,
`ε b` differ; here `n' = card C`, `x = T.raise` and `d = T.lower`. -/
theorem oscRows_E_sub_centre (a b : R) :
    (T.oscRows.E a b - if a = b then T.centre • 1 else 0) =
      (if ε a = ε b then 1 else T.globalSign : ℂ) •
      (∑ c : C, T.raise a c * T.lower b c + if a = b then (card C / 2 : ℂ) • 1 else 0) := by
  have h_unit : T.oscRows.E a b = (if ε a = ε b then 1 else T.globalSign : ℂ) •
      ∑ c, T.raise a c * T.lower b c + if a = b then (T.rowShift : ℂ) • 1 else 0 := by
    simp [oscRows_E, oscRowsUnit, glOp, Int.cast_smul_eq_zsmul]
  rw [h_unit]
  obtain rfl | hab := eq_or_ne a b
  · simp only [ite_true, centre]
    module
  · simp [hab]

/-- The column action of the matrix unit `(a, b)` less `T.swap.centre = T.columnShift - n/2` on the
diagonal is `-(∑ r, x_rb d_ra + (n/2) δ_ab)`, times the sign `T.globalSign` of the pair where the
signs `ε' a`, `ε' b` differ; here `n = card R`, `x = T.raise`, `d = T.lower`, and `T.swap` is `T`
with rows and columns exchanged. -/
theorem swap_oscRows_E_sub_centre (a b : C) :
    (T.swap.oscRows.E a b - if a = b then T.swap.centre • 1 else 0) =
      -(if ε' a = ε' b then 1 else T.globalSign : ℂ) •
        (∑ r : R, T.raise r b * T.lower r a + if b = a then (card R / 2 : ℂ) • 1 else 0) := by
  have h_unit : T.swap.oscRows.E a b = (if ε' a = ε' b then 1 else T.globalSign : ℂ) •
      -∑ r, T.lower r a * T.raise r b + if a = b then (T.columnShift : ℂ) • 1 else 0 := by
    simp [swap_oscRows_E, Int.cast_smul_eq_zsmul]
  rw [h_unit, show T.swap.centre = T.columnShift - card R / 2 from rfl]
  simp only [lower_mul_raise, true_and, sum_add_distrib, sum_const, card_univ]
  obtain rfl | hab := eq_or_ne a b
  · simp only [ite_true, ← Nat.cast_smul_eq_nsmul ℂ]
    module
  · simp [hab, hab.symm]

/-- The Casimir element of the row action `T.oscRows` with the centre `T.centre` removed is
`D₄ + (n + n') D₂ + n n'² / 4`, where `D₄ = T.quarticOp`, `D₂ = T.quadraticOp`, `n = card R` and
`n' = card C`. -/
theorem centredCasimir_oscRows : T.oscRows.centredCasimir T.centre =
    T.quarticOp + (card R + card C : ℂ) • T.quadraticOp +
      (card R * card C ^ 2 / 4 : ℂ) • 1 := by
  have h_comm (r : R) (c c' : C) : T.lower r c * T.raise r c' =
      T.raise r c' * T.lower r c + if c = c' then 1 else 0 := by simp [lower_mul_raise]
  -- The sign factors cancel in the products.
  have h_unsigned : T.oscRows.centredCasimir T.centre = ∑ a, ∑ b,
      (∑ c, T.raise a c * T.lower b c + if a = b then (card C / 2 : ℂ) • 1 else 0) *
        (∑ c, T.raise b c * T.lower a c + if b = a then (card C / 2 : ℂ) • 1 else 0) := by
    simp only [GlModule.centredCasimir, oscRows_E_sub_centre, smul_mul_smul_comm, sign_mul_sign,
      one_smul]
  rw [h_unsigned, sum_mul_eq_normal_order T.raise T.lower h_comm, quarticOp, quadraticOp]

/-- The Casimir element of the column action `T.swap.oscRows` with the centre `T.swap.centre`
removed is `D₄ + (n + n') D₂ + n² n' / 4`, where `D₄ = T.quarticOp`, `D₂ = T.quadraticOp`,
`n = card R` and `n' = card C`. -/
theorem centredCasimir_swap_oscRows : T.swap.oscRows.centredCasimir T.swap.centre =
    T.quarticOp + (card R + card C : ℂ) • T.quadraticOp +
      (card R ^ 2 * card C / 4 : ℂ) • 1 := by
  -- Normal ordering with the roles of rows and columns exchanged gives the same `D₄` and `D₂`.
  have h_comm (c : C) (r r' : R) : T.lower r c * T.raise r' c =
      T.raise r' c * T.lower r c + if r = r' then 1 else 0 := by simp [lower_mul_raise]
  have h_quadratic : ∑ c, ∑ r, T.raise r c * T.lower r c = T.quadraticOp := sum_comm
  -- The sign factors cancel in the products.
  have h_unsigned : T.swap.oscRows.centredCasimir T.swap.centre = ∑ a, ∑ b,
      (∑ r, T.raise r b * T.lower r a + if b = a then (card R / 2 : ℂ) • 1 else 0) *
        (∑ r, T.raise r a * T.lower r b + if a = b then (card R / 2 : ℂ) • 1 else 0) := by
    simp only [GlModule.centredCasimir, swap_oscRows_E_sub_centre, smul_mul_smul_comm,
      neg_mul_neg, sign_mul_sign, one_smul]
  rw [h_unsigned, sum_comm,
    sum_mul_eq_normal_order (fun c r ↦ T.raise r c) (fun c r ↦ T.lower r c) h_comm,
    T.sum_columns_eq_quarticOp, h_quadratic]
  module

/-- The centred Casimir element of the column action `T.swap.oscRows` is that of the row action
`T.oscRows` plus the constant `n n' d₀ / 4`, where `n = card R`, `n' = card C` and `d₀ = n - n'`. -/
theorem centredCasimir_swap_oscRows_eq_add : T.swap.oscRows.centredCasimir T.swap.centre =
    T.oscRows.centredCasimir T.centre + (card R * card C * (card R - card C) / 4 : ℂ) • 1 := by
  rw [centredCasimir_swap_oscRows, centredCasimir_oscRows]
  module

omit [DecidableEq R] [DecidableEq C] in
/-- The squares of the centred parameters `T.centredParam l r = l r - 2γ + n'` (with
`γ = T.rowShift`, `n' = card C`) sum to four times the sum of the squares of `λ_r - T.centre`, for
`l = 2λ`. -/
theorem sum_centredParam_sq (l : HCParam ε) :
    ∑ r : R, (T.centredParam l r : ℂ) ^ 2 = 4 * ∑ r : R, (l r / 2 - T.centre) ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  push_cast [centre]
  ring

end FockDualPair

/-- For matching parameters `l = 2λ`, `l' = 2λ'` of the pair `T` (both of large gap, with centred
parameters that are opposite or small), `|u|² - |ρ|² + n n' d₀ / 4 = |u'|² - |ρ'|²`. Here
`u = λ - T.centre` and `u' = λ' - T.swap.centre`, with the centres `T.rowShift - n'/2` and
`T.columnShift - n/2` of the row and column actions; `|u|²` is the sum of squares, `n = card R`,
`n' = card C`, `d₀ = n - n'`, and `n (n² - 1) / 12`, `n' (n'² - 1) / 12` are `|ρ|²`, `|ρ'|²`. -/
theorem IsMatch.centred_casimirValue_eq {T : FockDualPair ε ε' ι} {l : HCParam ε}
    {l' : HCParam ε'} (hm : IsMatch T l l') :
    (∑ r : R, (l r / 2 - T.centre) ^ 2 - card R * (card R ^ 2 - 1) / 12 +
        card R * card C * (card R - card C) / 4 : ℂ) =
      (∑ c : C, (l' c / 2 - T.swap.centre) ^ 2 - card C * (card C ^ 2 - 1) / 12 : ℂ) := by
  have h_unmatched :
      3 * (∑ r, (T.centredParam l r : ℂ) ^ 2 - ∑ c, (T.swap.centredParam l' c : ℂ) ^ 2) =
        (card R - card C) * ((card R - card C) ^ 2 - 1) :=
    mod_cast hm.three_mul_sum_sq_sub
  -- What remains is `n³ - n'³ - d₀³ = 3 n n' d₀`.
  rw [T.sum_centredParam_sq, T.swap.sum_centredParam_sq] at h_unmatched
  linear_combination h_unmatched / 12

end Casimir

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.FockJointHarmonics
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fischer end GRHReadable.New.Fischer
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.FockDualPair end GRHReadable.New.FockDualPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights of matched pairs and uniqueness of joint harmonics in Fock space

This file studies the weights of matched pairs of the parameters `l` and `l'` of a dual pair
`T : New.FockDualPair`. It proves that the joint harmonic is unique up to a scalar, and that one of
its two weights suffices for this. Here `New.FockDualPair.IsMatchedPair` says that row `r` is
matched with column `c`.

The proof of uniqueness has three steps.
* The weights relative to the vacuum: `New.IsMatch.relWeight_eq_neg`,
  `New.IsMatch.sign_mul_relWeight_nonneg`.
* Both polarisations in a raising operator kill a highest harmonic polynomial, and a row has
  variables of one sign: `New.DiscreteSeries.polarisation_eq_zero_of_isCompactPrimitive`,
  `New.DiscreteSeries.polarisation_self_eq_smul_of_isCompactPrimitive`.
* Such a polynomial does not vanish at the 0-1 matrix of the matching:
  `New.IsMatch.eval_matchingPoint_ne_zero`.

## Main definitions and results

* `New.IsMatch.unique`, `New.IsJointHarmonic.exists_eq_smul_of_row_weight`,
  `New.IsJointHarmonic.exists_eq_smul_of_column_weight`: the joint harmonic is unique up to a
  scalar, and one of its two weights suffices for this.
* `New.IsMatch.eval_matchingPoint_ne_zero`: a pre-joint harmonic does not vanish at the point
  `New.FockDualPair.matchingPoint`, the 0-1 matrix of the matching.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.FockDualPair.IsPreJointHarmonic`: `Φ ≠ 0` is killed by the compact raising operators of the
  columns and by the Laplacians of both sides, and is `K`-highest of weight `l.lowestKType` for
  rows.
* `New.FockDualPair.relWeight`: the entry in row `r` of the lowest `K`-type for `l`, minus the
  weight of the vacuum on a row of sign `ε r`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

noncomputable section

section JointHarmonicUnique

open _root_.Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.New.Fischer _root_.GRHReadable.New.Fock _root_.Int _root_.Finset.Int _root_.Units _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.FockDualPair

/-! ### The weights of rows and columns relative to the vacuum -/

/-- If the parameters `l` of the rows and `l'` of the columns are matched, then `l` has the gap
`500 * card R ^ 3 + A` for every `A` up to the number `card ι` of variables. -/
theorem IsMatch.hasLargeGap [Fintype ι] (hm : IsMatch T l l') {A : ℕ} (hA : A ≤ Fintype.card ι) :
    l.HasLargeGap A := by
  -- A matching has the gap `500 * (card R + card C) ^ 3`, and `A ≤ card ι = card R * card C`.
  have card_eq : Fintype.card ι = card R * card C := by
    rw [← Fintype.card_congr T.varEquiv, Fintype.card_prod]
  have mul_le : card R * card C ≤ card R * card C ^ 2 :=
    Nat.mul_le_mul_left (card R) (Nat.le_self_pow two_ne_zero (card C))
  refine hm.hasGap_row.mono ?_
  calc gapThreshold R A
      ≤ 500 * card R ^ 3 + card R * card C ^ 2 :=
        Nat.add_le_add_left ((hA.trans_eq card_eq).trans mul_le) _
    _ ≤ 500 * (card R + card C) ^ 3 := by ring_nf; lia

/-! ### Highest harmonic polynomials

A compact raising operator `E a b` is the difference of two polarisations. -/

/-- Let the entries of `l` be distinct, and let `P` be killed by the compact raising operators of
the rows and by the Laplacians of the columns. Fix a row `a` and a sign `s`. The polarisation
`∑ c, X_ac ∂P/∂X_bc` over the variables `X_bc` of sign `s` vanishes if `ε a = ε b` and
`s * l b < s * l a`. If `E a a` acts on `P` by the entry of the lowest `K`-type, and the weight
`T.relWeight l a` relative to the vacuum has sign `s` or is zero, then `P` is homogeneous of degree
`s * T.relWeight l a` in the variables of sign `s` of row `a` and free of those of sign `-s`. -/
theorem DiscreteSeries.polarisation_eq_of_isCompactPrimitive [DecidableEq R] [DecidableEq C]
    [Fintype ι] {P : MvPolynomial ι ℂ}
    (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    (h_harm : T.swap.IsLaplaceHarmonic P) (a : R) (s : ℤˣ) :
    (∀ b : R, ε a = ε b → s * l b < s * l a → T.polarisation P a b s = 0) ∧
      (T.oscRows.E a a P = (l.lowestKType a : ℂ) • P → 0 ≤ s * T.relWeight l a →
        T.polarisation P a a s = ((s * T.relWeight l a : ℤ) : ℂ) • P ∧
          ∀ c : C, T.varSign (a, c) = -s → _root_.MvPolynomial.pderiv (T.varEquiv (a, c)) P = 0) :=
  ⟨fun _ ↦ polarisation_eq_zero_of_isCompactPrimitive hl h_prim h_harm,
    polarisation_self_eq_smul_of_isCompactPrimitive hl h_prim h_harm⟩

/-! ### The value at the matrix of the matching -/

end New

end JointHarmonicUnique

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurOrthogonality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic representations of GL(n) on unitary groups: Schur orthogonality

A weight `(κ, e)` consists of the numbers `κ τ h` of columns of height `h` and an exponent `e τ` of
the determinant. Only the heights below `card n` enter the index type `New.WeylIndex n κ` and, for
square matrices, `New.schur`. `New.weylRep κ e g` is `∏ τ, det (g τ) ^ e τ` times `schur κ g`. These
representations are restricted to products of unitary groups `U(s)^Φ`. The file defines the
hermitian Gram form, which is invariant when all signs are `1` (`New.gramForm_conjWeylRep`, in
`Lib.GLn.SchurModule.SchurNorm`), and the highest vectors.

## Main definitions and results

* `New.conjWeylMatrix`, `New.conjWeylRep`: the conjugate action of weight `(κ, e)`, as matrices and
  as a representation: `g` acts by `New.weylRep κ e` at the entrywise complex conjugate of `g`.
* `New.gramForm`: the hermitian form `ξ* G η` of the Gram matrix `G = weylGramOver`.
* `New.decreasingPosition`, `New.highestVector`: the order that a vector `l` puts on the rows, and
  the evaluation vector at the frame of that order.
* `New.weylRep_coeff_eq_prod_weightMinors`: the matrix coefficient of `New.weylRep κ e` at a highest
  vector is a product of the functions `New.weightMinors`, products of principal minors.
* `New.schur_orthogonality`: Schur's orthogonality relations on the compact group U(n)^Φ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.WeylIndex`: The type of families of chosen standard fillings over the places, in the case
  where the row type is the same finite type n at every place, that is
  `WeylIndexFamily (fun _ ↦ n) κ`; `WeylIndexFamily` allows a row type n_τ at each place τ.
* `New.nablaBasis`: For a family i of chosen standard fillings, the polynomial b_i, the product over
  the places τ of the minor products of the fillings i_τ.
* `New.weylEval`: For an array y, the vector of the values b_i(y).
* `New.weightMinors`: For a matrix `g` and integer weights `l`, the product over integers `t` of the
  principal minor of `g` on `{i | t ≤ l i}`, each factor with `t ≤ 0` divided by `det g`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

noncomputable section

/-!
## The conjugate representation, Gram form and highest vector

* `New.hcParameter`, `New.IsHCParam`: twice the Harish-Chandra parameter of a weight.
* `New.Exchange.schur_eq_one`: the Schur matrix when all columns have full height.
-/

section CompactRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) {s : n → ℤˣ}

/-! ### Highest vector and Harish-Chandra parameter -/

variable {κ}

omit [DecidableEq Φ] in
/-- If all columns of `κ` have height `card n` (`κ τ k = 0` for `k ≠ card n`), every basis
polynomial `nablaBasis R _ κ j` is the empty product `1`. -/
lemma Exchange.nablaBasis_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (j : WeylIndexFamily (fun _ : Φ ↦ n) κ) :
    nablaBasis R (fun _ : Φ ↦ n) κ j = 1 := by
  -- There is no column of height `h < card n`, so all the products of minors are empty.
  have no_column (τ : Φ) (h : Fin (card n)) : IsEmpty (Fin (κ τ h)) := by
    rw [hκ τ h h.isLt.ne]
    infer_instance
  simp [nablaBasis, tableauPoly, univ_eq_empty]

/-- If all columns of `κ` have height `card n` (`κ τ k = 0` for `k ≠ card n`), the Schur matrix of
every tuple `z` of square matrices is the `1 × 1` identity matrix. -/
lemma Exchange.schur_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (z : Φ → Matrix n n R) : schur κ z = 1 := by
  -- Both sides expand the constant basis polynomial `1` in the same way.
  have h_expansion (i : WeylIndexFamily (fun _ : Φ ↦ n) κ) :
      ∑ j : WeylIndexFamily (fun _ : Φ ↦ n) κ, (1 : Matrix _ _ R) i j •
          (nablaBasis R (fun _ : Φ ↦ n) κ j *
            detPow R (fun _ : Φ ↦ n) (schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n) κ)) =
        rowSubst z (nablaBasis R (fun _ : Φ ↦ n) κ i) := by
    simp [nablaBasis_eq_one hκ, Matrix.one_apply]
  exact GL.schur_eq_of_expansion h_expansion

end New

end CompactRep

/-!
## Matrix coefficients and Schur's orthogonality relations on U(n)^Φ

* `New.exists_intertwining_mean`: averaging a matrix over a compact group gives an intertwiner.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.PolynomialVectors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- If γ is a curve in U(ε) with γ(0) = 1 whose matrix has derivative Y at 0, then
t ↦ `New.Fock.realWeil`(γ(t)) v_P has derivative v_Q at 0 in the Fock space `New.Fock.fockSpace` ε.
Here Q = `New.Fock.weilDeriv` ε Y P = Σ_{a,b} Y_ab A_a B_b P is a polynomial, viewed in the Fock
space as v_Q, and A_a B_b is the ε-dependent quadratic operator in the X_i and ∂_i given by
`New.Fock.glOp` ε a b.

A special case of the standard infinitesimal action of the oscillator representation in the
Bargmann–Fock model by quadratic operators in X_i and ∂_i. -/
theorem hasDerivAt_realWeil [DecidableEq ι] {γ : ℝ → USign ε} {Y : Matrix ι ι ℂ} (hγ_zero : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ ↦ ((γ t : GL ι ℂ) : Matrix ι ι ℂ)) Y 0) (P : MvPolynomial ι ℂ) :
    HasDerivAt (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) (weilDeriv ε Y P) 0 := by
  -- Let `D P` be the derivative of `realWeil (γ t) (polyVector ε P)` at `0`. The form
  -- `B Q P = fockInner Q (D P - weilDeriv ε Y P)` vanishes at `(1, 1)` and moves the operators
  -- `raiseOp`, `lowerOp` from one side to the other, so it is `0`; and the vectors `polyVector ε Q`
  -- are dense.
  -- `Y` is skew-adjoint for the signs, written with `starRingEnd` as the terms below are.
  have skew (i j : ι) : starRingEnd ℂ (Y j i) * ε j = -(ε i * Y i j) :=
    star_mul_sign_eq_neg_sign_mul_of_hasDerivAt hγ_zero hγ i j
  have h_diff := differentiableAt_realWeil_polyVector hγ_zero hγ
  let D : MvPolynomial ι ℂ →ₗ[ℂ] fockSpace ε :=
    { toFun := fun P ↦ deriv (fun t : ℝ ↦ realWeil (γ t) (polyVector ε P)) 0
      map_add' := by simp [h_diff]
      map_smul' := by simp [h_diff, deriv_fun_const_smul] }
  let B : MvPolynomial ι ℂ →ₗ⋆[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
    (fockInner.toLinearMap₁₂ ∘ₛₗ polyVector ε).compl₂ (D - polyVector ε ∘ₗ weilDeriv ε Y)
  have B_apply (Q P : MvPolynomial ι ℂ) :
      B Q P = fockInner Q (D P) - fockInner Q (polyVector ε (weilDeriv ε Y P)) := by simp [B]
  have pair_deriv (Q P : MvPolynomial ι ℂ) :
      HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) Q P) (fockInner Q (D P)) 0 :=
    (h_diff P).hasDerivAt.map_clm _
  -- At `(1, 1)` both terms are minus the trace of the negative block of `Y`: the vacuum coefficient
  -- of `realWeil u` is the inverse of the determinant det(P₊ + P₋u) in
  -- `hasDerivAt_det_posProj_add_mul`.
  have B_one : B 1 1 = 0 := by
    have vacuum_coeff :
        HasDerivAt (fun t : ℝ ↦ fockMatrixCoeff (γ t) 1 1) (-((1 - posProj ε) * Y).trace) 0 := by
      -- (`using!`: the two sides differ only in the instance path of `ℂ` as a module over `ℝ`.)
      simpa [principalMinor_sign_eq_det, hγ_zero] using!
        (hasDerivAt_det_posProj_add_mul hγ_zero hγ).inv
    -- Pairing with the vacuum evaluates at `0` (`valueAt_zero_polyVector_glOp_one`).
    rw [B_apply, (pair_deriv 1 1).unique vacuum_coeff, trace_mul_comm]
    simp [weilDeriv, trace, mul_apply, ← valueAt_apply, valueAt_zero_polyVector_glOp_one, mul_sub,
      sum_sub_distrib, one_apply]
  -- At `u = 1` the relations `fockMatrixCoeff_raiseOp` and `fockMatrixCoeff_lowerOp` say that
  -- `raiseOp ε i` and `ε i * lowerOp ε i` are adjoint.
  have raise_adjoint (P Q : MvPolynomial ι ℂ) (i : ι) :
      fockInner (polyVector ε Q) (polyVector ε (raiseOp ε i P)) =
        ε i * fockInner (polyVector ε (lowerOp ε i Q)) (polyVector ε P) := by
    simpa [one_apply] using fockMatrixCoeff_raiseOp (ε := ε) 1 P Q i
  have lower_adjoint (P Q : MvPolynomial ι ℂ) (i : ι) :
      ε i * fockInner (polyVector ε Q) (polyVector ε (lowerOp ε i P)) =
        fockInner (polyVector ε (raiseOp ε i Q)) (polyVector ε P) := by
    simpa [one_apply] using fockMatrixCoeff_lowerOp (ε := ε) 1 P Q i
  -- The commutators of `weilDeriv ε Y = ∑ Y a b • raiseOp ε a * lowerOp ε b` with `raiseOp ε j`
  -- and `lowerOp ε j`, by `canonical_commutation`.
  have comm_raise (j : ι) (P : MvPolynomial ι ℂ) : weilDeriv ε Y (raiseOp ε j P) =
      raiseOp ε j (weilDeriv ε Y P) + ∑ a : ι, Y a j • raiseOp ε a P := by
    simp [weilDeriv, glOp, canonical_commutation, apply_ite (DFunLike.coe _), sum_add_distrib]
  have comm_lower (j : ι) (P : MvPolynomial ι ℂ) : weilDeriv ε Y (lowerOp ε j P) =
      lowerOp ε j (weilDeriv ε Y P) - ∑ b : ι, Y j b • lowerOp ε b P := by
    simp [weilDeriv, glOp, canonical_commutation, sum_add_distrib]
  -- Differentiating the relations (`fockInner_raiseOp_eq_of_hasDerivAt` and
  -- `fockInner_lowerOp_eq_of_hasDerivAt`) gives terms with `Y` that match these commutators, so
  -- `B` moves `raiseOp` and `lowerOp` from one side to the other.
  have move_raise (j : ι) (P Q : MvPolynomial ι ℂ) :
      B Q (raiseOp ε j P) = ε j * B (lowerOp ε j Q) P := by
    simp only [B_apply, fockInner_raiseOp_eq_of_hasDerivAt hγ_zero hγ pair_deriv, comm_raise,
      map_add, map_sum, map_smul, smul_eq_mul, raise_adjoint, ← mul_assoc]
    ring
  have move_lower (j : ι) (P Q : MvPolynomial ι ℂ) :
      ε j * B Q (lowerOp ε j P) = B (raiseOp ε j Q) P := by
    simp only [B_apply, mul_sub, fockInner_lowerOp_eq_of_hasDerivAt hγ_zero hγ pair_deriv,
      comm_lower, map_sub, map_sum, map_smul, smul_eq_mul, mul_sum, ← lower_adjoint, ← mul_assoc,
      skew, neg_mul, sum_neg_distrib]
    ring
  -- One of `raiseOp ε j`, `lowerOp ε j` is multiplication by `X j`, the other a derivative up to
  -- sign. So for either sign the moves read as follows; they reduce `P`, and then `Q`, to
  -- constants.
  have B_mul_X_right (j : ι) (P Q : MvPolynomial ι ℂ) : B Q (P * X j) = B (_root_.MvPolynomial.pderiv j Q) P := by
    obtain hj | hj := units_eq_one_or (ε j)
    · simpa [raiseOp, lowerOp, hj, mul_comm] using move_raise j P Q
    · simpa [raiseOp, lowerOp, hj, mul_comm] using move_lower j P Q
  have B_mul_X_left (j : ι) (P Q : MvPolynomial ι ℂ) : B (Q * X j) P = B Q (_root_.MvPolynomial.pderiv j P) := by
    obtain hj | hj := units_eq_one_or (ε j)
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (move_lower j P Q).symm
    · simpa [raiseOp, lowerOp, hj, mul_comm] using (move_raise j P Q).symm
  have B_zero (Q : MvPolynomial ι ℂ) : B Q P = 0 :=
    MvPolynomial.sesqForm_apply_eq_zero_of_mul_X_eq_pderiv B B_one B_mul_X_right B_mul_X_left Q P
  -- The vectors `polyVector ε Q` are dense, so `D P - weilDeriv ε Y P` is orthogonal to everything.
  have orth (v : fockSpace ε) : fockInner v (D P - polyVector ε (weilDeriv ε Y P)) = 0 :=
    isClosed_property denseRange_polyVector (fockInner.flip _).isClosed_ker B_zero v
  have h_D_eq : D P = polyVector ε (weilDeriv ε Y P) :=
    eq_of_sub_eq_zero (eq_zero_of_modelInner_self (orth _))
  exact (h_diff P).hasDerivAt.congr_deriv h_D_eq

end FockDerivative

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.OscillatorPair
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.fockPairing_toPoly_nablaBasis _root_.GRHReadable.New.fockPairing_toPoly_toPoly _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

namespace New.Fock

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- The matrix `complexLinearPart u` is invertible, since both diagonal blocks of u are. -/
noncomputable instance instInvertibleMatrixComplexComplexLinearPart : Invertible (complexLinearPart u) :=
  invertibleOfIsUnitDet (complexLinearPart u) <| by
    have h_pos : principalMinor (u : Matrix ι ι ℂ) (fun i : ι ↦ ¬ε i = -1) =
        (u : Matrix ι ι ℂ).det * realMultiplier u := U.principalMinor_compl u
    rw [det_complexLinearPart, h_pos]
    simp [realMultiplier_ne_zero, GeneralLinearGroup.det_ne_zero]

variable {κ : Sort*} {d : ι → κ}

/-- Let u in U(ε) be block diagonal for the labels d, and let C = `New.Fock.complexLinearPart` u be
the matrix P₊uP₊ + P₋ūP₋, where P₊, P₋ project on the coordinates with εᵢ = 1 and εᵢ = −1 and ū is
the entrywise conjugate of u. If ∂_k Q = 0 for all k with d_k = d_i and ε_k ≠ ε_i, then ⟨v_Q, ω₀(u)
v_{∂_i P}⟩ = ∑_k conj(C_ki) ⟨v_{X_k Q}, ω₀(u) v_P⟩. Here `fockMatrixCoeff u Q P` is ⟨v_Q, ω₀(u)
v_P⟩, a coefficient of the Weil representation ω₀, and v_P = `polyVector ε P` is the Fock vector of
P. -/
lemma fockMatrixCoeff_pderiv (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {i : ι}
    (hQ : ∀ k : ι, d k = d i → ε k ≠ ε i → _root_.MvPolynomial.pderiv k Q = 0) :
    fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) =
      ∑ k : ι, star (complexLinearPart u k i) * fockMatrixCoeff u (X k * Q) P := by
  -- In the relations between `raiseOp` and `lowerOp` the terms `k` of the other sign vanish: they
  -- are derivatives of `Q` if `d k = d i`, and otherwise the entry of `u` is zero.
  have h_other (k : ι) (hk : ε k ≠ ε i) :
      (u : Matrix ι ι ℂ) k i = 0 ∨ fockMatrixCoeff u (_root_.MvPolynomial.pderiv k Q) P = 0 := by
    by_cases h_label : d k = d i
    · simp [hQ k h_label hk]
    · simp [hd k i h_label]
  have h_raise : fockMatrixCoeff u Q (raiseOp ε i P) =
      ∑ k : ι, (u : Matrix ι ι ℂ) k i * ε k * fockMatrixCoeff u (lowerOp ε k Q) P :=
    fockMatrixCoeff_raiseOp u P Q i
  have h_lower : ε i * fockMatrixCoeff u Q (lowerOp ε i P) =
      ∑ k : ι, star ((u : Matrix ι ι ℂ) k i) * fockMatrixCoeff u (raiseOp ε k Q) P :=
    fockMatrixCoeff_lowerOp u P Q i
  obtain hi | hi := units_eq_one_or (ε i)
  · have h_left : fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) = ε i * fockMatrixCoeff u Q (lowerOp ε i P) := by
      simp [lowerOp, hi]
    rw [h_left, h_lower]
    refine sum_congr rfl fun k _ ↦ ?_
    obtain hk | hk := units_eq_one_or (ε k)
    · simp [complexLinearPart_apply, raiseOp, hi, hk]
    · simpa [complexLinearPart_apply, raiseOp, hi, hk] using h_other k
  · have h_left : fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) = -fockMatrixCoeff u Q (raiseOp ε i P) := by
      simp [raiseOp, hi]
    rw [h_left, h_raise, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    obtain hk | hk := units_eq_one_or (ε k)
    · simpa [complexLinearPart_apply, lowerOp, hi, hk] using h_other k
    · simp [complexLinearPart_apply, lowerOp, hi, hk]

/-- Let u ∈ U(diag ε) satisfy u_ij = 0 whenever d_i ≠ d_j. Let A = (`New.Fock.complexLinearPart`
u)⁻¹, where `complexLinearPart u` = P₊ u P₊ + P₋ ū P₋, with P₊ and P₋ the projections onto the
positive and negative coordinates and ū the entrywise conjugate of u. If ∂_i Q = 0 for all i with
d_i = d_j and ε_i ≠ ε_j, then ⟨v_{X_j Q}, ω₀(u) v_P⟩ = ∑_i conj(A_ij) ⟨v_Q, ω₀(u) v_{∂_i P}⟩. Here
`fockMatrixCoeff u Q P` is the Weil-representation coefficient ⟨v_Q, ω₀(u) v_P⟩, and conj(A_ij) is
written as the entry (j, i) of the inverse of the conjugate transpose. -/
lemma fockMatrixCoeff_X_mul (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {j : ι}
    (hQ : ∀ i : ι, d i = d j → ε i ≠ ε j → _root_.MvPolynomial.pderiv i Q = 0) :
    fockMatrixCoeff u (X j * Q) P =
      ∑ i : ι, (complexLinearPart u)ᴴ⁻¹ j i * fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) := by
  -- Solve the equations `fockMatrixCoeff_pderiv` for the indices with the label and sign of `j`.
  let w (k : ι) : ℂ := fockMatrixCoeff u (X k * Q) P
  let b (i : ι) : Prop := d i = d j ∧ ε i = ε j
  have h_row (i : ι) (hi : b i) :
      ((complexLinearPart u)ᴴ *ᵥ w) i = fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) := by
    obtain ⟨hi_label, hi_sign⟩ := hi
    rw [fockMatrixCoeff_pderiv u hd P fun k hk_label hk_sign ↦
      hQ k (hk_label.trans hi_label) (hk_sign.trans_eq hi_sign)]
    simp [mulVec, dotProduct, w]
  -- The indices that are not in `b` do not enter row `j` of the inverse: `(complexLinearPart u)ᴴ`
  -- is block triangular for `b`, with the order `False < True` on propositions.
  let := Prop.linearOrder
  have h_block : (complexLinearPart u)ᴴ.BlockTriangular b := fun i k hik ↦ by
    obtain ⟨⟨hi_label, hi_sign⟩, hk⟩ : b i ∧ ¬b k := by simpa [lt_iff_le_not_ge] using hik.not_ge
    by_cases h_label : d k = d i
    · have h_sign : ε k ≠ ε i := fun h_eq ↦ hk ⟨h_label.trans hi_label, h_eq.trans hi_sign⟩
      simp [complexLinearPart_apply, h_sign]
    · simp [complexLinearPart_apply, hd k i h_label]
  have h_zero (i : ι) (hi : ¬b i) : (complexLinearPart u)ᴴ⁻¹ j i = 0 :=
    blockTriangular_inv_of_blockTriangular h_block (by simp [b, lt_iff_le_not_ge, hi])
  calc w j = ((complexLinearPart u)ᴴ⁻¹ *ᵥ (complexLinearPart u)ᴴ *ᵥ w) j := by simp
    _ = ∑ i : ι, (complexLinearPart u)ᴴ⁻¹ j i * fockMatrixCoeff u Q (_root_.MvPolynomial.pderiv i P) := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : b i <;> simp [h_row, h_zero, hi]

/-- Let u in U(ε) be block diagonal for the labels d, and let P be killed by ∂_i∂_j whenever
d_i = d_j and ε_i ≠ ε_j. Then ⟨v_1, ω₀(u) v_P⟩ = (det z)⁻¹ ⟨v_1, v_P⟩. Here ω₀ is the Weil
representation, v_P = `polyVector ε P` is the Fock vector of P (v_1 is the vacuum), and z is the
negative block of u (its determinant is the `principalMinor`). -/
lemma fockMatrixCoeff_one_left (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, d i = d j → ε i ≠ ε j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0) :
    fockMatrixCoeff u 1 P =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ *
        fockInner (polyVector ε 1) (polyVector ε P) := by
  -- Induction on `P` in the subspace of polynomials for which the identity holds.
  set c : ℂ := (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹
  let S : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {P | fockMatrixCoeff u 1 P = c * fockInner (polyVector ε 1) (polyVector ε P)}
      add_mem' := by simp +contextual [mul_add, add_mul]
      zero_mem' := by simp
      smul_mem' := by simp +contextual [mul_left_comm, mul_assoc] }
  -- For `P = 1` this is the overlap of the vacuum with its image.
  have h_one : 1 ∈ S := by simp [S, c, realVac, realWeil_vacVector_apply_zero]
  refine harmonic_induction (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) S h_one (fun j R _ hR ↦ ?_) P
    fun i j ⟨h_label, h_sign⟩ ↦ hP i j h_label h_sign
  -- Both sides vanish on `X j * R`. On the left move `u` across as `u⁻¹`, which is block diagonal
  -- too, and apply `fockMatrixCoeff_X_mul`.
  have hd_inv (i k : ι) (hik : d i ≠ d k) : ((u⁻¹ : USign ε) : Matrix ι ι ℂ) i k = 0 := by
    rw [U.coe_inv IsHermitianInvolution.mul_self]
    simp [signMatrix, hd k i hik.symm]
  have h_inv : fockMatrixCoeff u⁻¹ (X j * R) 1 = 0 := by
    simpa using fockMatrixCoeff_X_mul u⁻¹ hd_inv 1 fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩
  have h_left : fockMatrixCoeff u 1 (X j * R) = star (fockMatrixCoeff u⁻¹ (X j * R) 1) := by
    rw [RCLike.star_def, conj_modelInner,
      ← modelInner_weilRep (realAction ε) u (realWeil u⁻¹ (polyVector ε 1)), rep_apply_apply]
    simp
  change fockMatrixCoeff u 1 (X j * R) = c * fockInner (polyVector ε 1) (polyVector ε (X j * R))
  rw [h_left, h_inv, ← conj_modelInner (polyVector ε (X j * R)), fockInner_X_mul]
  simp

/-- Matrix coefficients of the Weil representation ω₀ between harmonic polynomials. Let u in U(ε) be
block diagonal for the labels d, and let P, Q be killed by ∂_i∂_j whenever d_i = d_j and ε_i ≠ ε_j.
Then ⟨v_Q, ω₀(u) v_P⟩ = (det z)⁻¹ ⟨v_Q′, v_P⟩. Here v_P = `polyVector ε P` is the Fock vector of P,
z is the block of u on the coordinates with εᵢ = −1 (its determinant is the `principalMinor`), and
Q′ = `linSubst A Q` is Q after the substitution X_j ↦ Σ_i A_ij X_i, with A = C⁻¹ for
C = `New.Fock.complexLinearPart` u = P₊uP₊ + P₋ūP₋ (P₊, P₋ the projections on the positive and
negative coordinates, ū the entrywise conjugate). -/
lemma fockMatrixCoeff_eq_fockInner (hd : ∀ i j : ι, d i ≠ d j → (u : Matrix ι ι ℂ) i j = 0)
    (Q : MvPolynomial ι ℂ) (hQ : ∀ i j : ι, d i = d j → ε i ≠ ε j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j Q) = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j : ι, d i = d j → ε i ≠ ε j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0) :
    fockMatrixCoeff u Q P =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ *
        fockInner (polyVector ε (linSubst (complexLinearPart u)⁻¹ Q)) (polyVector ε P) := by
  -- Induction on `Q`, for all harmonic `P` at once: both sides obey the rule
  -- `fockMatrixCoeff_X_mul`, and derivatives of harmonic polynomials are harmonic.
  set c : ℂ := (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹
  set A : Matrix ι ι ℂ := (complexLinearPart u)⁻¹ with hA
  let S : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {Q : MvPolynomial ι ℂ | ∀ P : MvPolynomial ι ℂ,
        (∀ i j : ι, d i = d j → ε i ≠ ε j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0) →
        fockMatrixCoeff u Q P = c * fockInner (polyVector ε (linSubst A Q)) (polyVector ε P)}
      add_mem' := by simp +contextual [mul_add]
      zero_mem' := by simp
      smul_mem' := by simp +contextual [mul_left_comm] }
  have h_one : 1 ∈ S := fun P hP ↦ by rw [map_one, fockMatrixCoeff_one_left u hd P hP]
  refine harmonic_induction (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) S h_one
    (fun j R h_ind hR P hP ↦ ?_) Q (fun i j ⟨h_label, h_sign⟩ ↦ hQ i j h_label h_sign) P hP
  have h_deriv (i k l : ι) (h_label : d k = d l) (h_sign : ε k ≠ ε l) :
      _root_.MvPolynomial.pderiv k (_root_.MvPolynomial.pderiv l (_root_.MvPolynomial.pderiv i P)) = 0 := by
    rw [pderiv_comm l i, pderiv_comm k i, hP k l h_label h_sign, map_zero]
  have h_subst : linSubst A (X j * R) = ∑ i : ι, A i j • (X i * linSubst A R) := by
    simp [linSubst, sum_mul]
  calc fockMatrixCoeff u (X j * R) P
    _ = ∑ i : ι, star (A i j) * fockMatrixCoeff u R (_root_.MvPolynomial.pderiv i P) := by
      simp only [fockMatrixCoeff_X_mul u hd P fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩, hA,
        ← conjTranspose_nonsing_inv, conjTranspose_apply]
    _ = ∑ i : ι, star (A i j) *
          (c * fockInner (polyVector ε (linSubst A R)) (polyVector ε (_root_.MvPolynomial.pderiv i P))) :=
      sum_congr rfl fun i _ ↦ by rw [h_ind (_root_.MvPolynomial.pderiv i P) (h_deriv i)]
    _ = c * fockInner (polyVector ε (linSubst A (X j * R))) (polyVector ε P) := by
      simp [h_subst, fockInner_X_mul, mul_sum, mul_left_comm]

end New.Fock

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

/-- For `g` in U(ε′) and `h` in U(ε), the ℓ² operator norm of the matrix `h ⊗ₖ g⁻¹ᵀ` of
`pairHom ε ε' (g, h)` is at most `‖g‖ * ‖h‖`. -/
lemma norm_pairHom_le (g : USign ε') (h : USign ε) :
    ‖(pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ)‖ ≤
      ‖(g : Matrix C C ℂ)‖ * ‖(h : Matrix R R ℂ)‖ := by
  -- The matrix is `(1 ⊗ₖ g⁻¹ᵀ) * (h ⊗ₖ 1)`. Both factors are values of star algebra homomorphisms
  -- between C⋆-algebras, which do not increase the norm.
  let k : TensorProduct ℂ (Matrix R R ℂ) (Matrix C C ℂ) →⋆ₐ[ℂ] Matrix (R × C) (R × C) ℂ :=
    (kroneckerStarAlgEquiv R C ℂ).toStarAlgHom
  let left : Matrix R R ℂ →⋆ₐ[ℂ] Matrix (R × C) (R × C) ℂ := k.comp ⟨includeLeft, by simp⟩
  let right : (Matrix C C ℂ)ᵐᵒᵖ →⋆ₐ[ℂ] Matrix (R × C) (R × C) ℂ :=
    k.comp ⟨includeRight.comp (transposeAlgEquiv C ℂ ℂ).symm.toAlgHom, fun x ↦ by
      simp [star_eq_conjTranspose, conjTranspose, transpose_map]⟩
  have h_prod : (pairHom ε ε' (g, h) : Matrix (R × C) (R × C) ℂ) =
      right (.op (g⁻¹ : USign ε')) * left h := by
    change _ = (1 ⊗ₖ ((g⁻¹ : USign ε') : Matrix C C ℂ)ᵀ) * ((h : Matrix R R ℂ) ⊗ₖ 1)
    simp [← mul_kronecker_mul, coe_pairHom]
  calc _ ≤ ‖right (.op (g⁻¹ : USign ε'))‖ * ‖left h‖ := by grw [h_prod, norm_mul_le]
    _ ≤ ‖(g : Matrix C C ℂ)‖ * ‖(h : Matrix R R ℂ)‖ := by
      grw [norm_apply_le right, norm_apply_le left, MulOpposite.norm_op, U.norm_inv]

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (f : USign ε →* USign ε') (γ : ℤ)

variable {f : USign ε →* USign ε'} {γ : ℤ}

/-- Let `f` be a homomorphism from U(ε) to U(ε′) with `f (exp Y) = c • F (exp (c • Y))` for `Y` in
the Lie algebra of U(ε), where `F` is a linear map and `c` a sign. Let `ρ` be the `gl R`-module on
polynomials with action `Y ↦ weilDeriv ε' (F Y) + γ * trace Y`. Then `ρ` is the derivative of
`detTwist f γ` on the vectors `polyVector ε' P` of polynomials `P`. -/
lemma isDerivedAction_detTwist {ρ : GlModule R (MvPolynomial C ℂ)}
    (F : Matrix R R ℂ →ₗ[ℂ] Matrix C C ℂ) (c : ℤˣ)
    (hρ : ρ.ρ = weilDeriv ε' ∘ₗ F + (γ : ℂ) • (traceLinearMap R ℂ ℂ).smulRight 1)
    (h_exp : ∀ Y : unitaryLie (signMatrix ε),
      (f (expU Y) : Matrix C C ℂ) = c • F (NormedSpace.exp (c • (Y : Matrix R R ℂ)))) :
    IsDerivedAction (detTwist f γ) (polyVector ε') ρ := by
  -- Product rule for `det ^ γ` times `realWeil ∘ f` along `t ↦ expU (t • Y)`.
  intro Y P
  have h_one : expU ((0 : ℝ) • Y) = 1 := Subtype.ext (Units.ext (by simp))
  have h_det : HasDerivAt (fun t : ℝ ↦ (expU (t • Y) : Matrix R R ℂ).det) Y.val.trace 0 := by
    simpa using hasDerivAt_det_of_eq_one (by simp) (hasDerivAt_exp_smul_const Y.val (0 : ℝ))
  have h_zpow :
      HasDerivAt (fun t : ℝ ↦ (expU (t • Y) : Matrix R R ℂ).det ^ γ) (γ * Y.val.trace) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_zpow γ _ (by simp)).comp 0 h_det
  -- The matrix of `f (expU (t • Y))` is `c • F (exp (t • c • Y))`, and `c * c = 1`.
  have h_f : HasDerivAt (fun t : ℝ ↦ (f (expU (t • Y)) : Matrix C C ℂ)) (F Y) 0 := by
    have h_curve : HasDerivAt (fun t : ℝ ↦ c • F (NormedSpace.exp (t • c • Y.val))) (F Y) 0 := by
      refine ((hasDerivAt_exp_smul_const (c • Y.val) 0).map_clm (.mk (c • F))).congr_deriv ?_
      simp [smul_smul]
    simpa [h_exp, smul_comm c] using h_curve
  have h_weil : HasDerivAt (fun t : ℝ ↦ realWeil (f (expU (t • Y))) (polyVector ε' P))
      (polyVector ε' (weilDeriv ε' (F Y) P)) 0 :=
    hasDerivAt_realWeil (by rw [h_one, map_one]) h_f P
  exact (h_zpow.smul h_weil).congr_deriv (by simp [hρ, smul_smul])

/-- Let π = `detTwist f γ` be the representation of U(ε) on the Fock space in which g acts by
det(g)^γ · `realWeil` (f g), the Weil representation of U(ε′) pulled back along the homomorphism `f`
and twisted by the γ-th power of the determinant. Let `z` in U(ε) and its image `f z` in U(ε′) be
positive definite, with `f z` block diagonal for labels `d` of the variables, and let `P ≠ 0` be a
polynomial killed by ∂_i∂_j whenever `i` and `j` have the same label and opposite signs. Then the
matrix coefficient ⟨v_P, π(z) v_P⟩ at the Fock vector v_P = `polyVector ε' P` is a positive real
number. -/
lemma fockInner_detTwist_pos {κ : Sort*} (d : C → κ) {P : MvPolynomial C ℂ} {z : USign ε}
    (hP_ne : P ≠ 0) (hz_pos : (z : Matrix R R ℂ).PosDef) (hfz_pos : (f z : Matrix C C ℂ).PosDef)
    (h_block : ∀ i j : C, d i ≠ d j → (f z : Matrix C C ℂ) i j = 0)
    (h_harmonic : ∀ i j : C, d i = d j → ε' i ≠ ε' j → _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j P) = 0) :
    0 < fockInner (polyVector ε' P) (detTwist f γ z (polyVector ε' P)) := by
  -- The determinant of `z` is positive and of modulus one, so the twist `det z ^ γ` is `1`.
  have h_det : (z : Matrix R R ℂ).det = 1 := by
    simpa using Complex.eq_coe_norm_of_nonneg hz_pos.det_pos.le
  suffices h_pos : 0 < fockInner (polyVector ε' P) (realWeil (f z) (polyVector ε' P)) by
    simpa [h_det] using h_pos
  -- The diagonal blocks of `f z` are positive, so `(complexLinearPart (f z))⁻¹ = b * bᴴ`.
  have h_nonneg : 0 ≤ complexLinearPart (f z) := by
    have h_proj (η : C → ℤˣ) : 0 ≤ posProj η := by simp [le_iff, posProj, apply_ite]
    exact add_nonneg (conjugate_nonneg_of_nonneg hfz_pos.posSemidef.nonneg (h_proj ε'))
      (conjugate_nonneg_of_nonneg (by simp [le_iff, hfz_pos.posSemidef]) (h_proj (-ε')))
  obtain ⟨b, hb⟩ : ∃ b : Matrix C C ℂ, (complexLinearPart (f z))⁻¹ = b * bᴴ :=
    CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h_nonneg.posSemidef.inv.nonneg
  have h_subst_ne : linSubst bᴴ P ≠ 0 := fun h_zero ↦ by
    -- Substitution by `b`, then by `complexLinearPart (f z)`, undoes substitution by `bᴴ`.
    have h_undo : linSubst (complexLinearPart (f z)) (linSubst b (linSubst bᴴ P)) = P := by
      simp [← linSubst_mul, ← hb]
    simp [h_zero, hP_ne.symm] at h_undo
  -- The coefficient is the inverse determinant of the negative block of `f z` times `⟨v_Q, v_P⟩`,
  -- where `Q = linSubst (b * bᴴ) P`. Moving `b` to the other side turns the second factor into
  -- the square norm of `linSubst bᴴ P`.
  have h_coeff : fockInner (polyVector ε' P) (realWeil (f z) (polyVector ε' P)) =
      (principalMinor (f z) (ε' · = -1))⁻¹ *
        fockPairing ℂ (map (starRingEnd ℂ) (linSubst bᴴ P)) (linSubst bᴴ P) := by
    refine (fockMatrixCoeff_eq_fockInner (f z) h_block P h_harmonic P h_harmonic).trans ?_
    rw [hb, linSubst_mul, fockInner_polyVector, map_linSubst,
      show b.map (starRingEnd ℂ) = bᴴᵀ from rfl, ← fockPairing_linSubst]
  rw [h_coeff]
  exact mul_pos (inv_pos.2 (hfz_pos.submatrix Subtype.val_injective).det_pos)
    (fockPairing_star_self_pos h_subst_ne)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ι → ℤˣ} (T : FockDualPair ε ε' ι)
  (π : USign ε →* fockSpace η →L[ℂ] fockSpace η)

/-! ### Oscillator pairs -/

/-! ### The left and right actions on matrices -/

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {ε : R → ℤˣ}
  {ε' : C → ℤˣ}

/-- For finite R, C with signs ε, ε′, let U(ε) act on R × C matrices by x ↦ hx (`pairHom ε ε'` at
(1, h)). On the Fock space with sign ε_r ε′_c at the entry (r, c), the representation π : h ↦ (det
h)^γ ω(x ↦ hx) (`detTwist`), with ω = `New.Fock.realWeil`, is a `New.OscillatorRep`, for the data
`New.FockDualPair.std` (sign 1, constants γ and γ′ + |R|): it is unitary, its derivative is the row
action of these data, and ⟨v_P, π(z) v_P⟩ > 0 for positive definite z and nonzero P satisfying
`IsTermwiseHarmonic`. -/
lemma oscillatorRep_detTwist_inr (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ) := by
  refine ⟨isUnitaryRep_detTwist fun {z} ↦ norm_pairHom_le ε ε' 1 z, ?_,
    fun P z hP_ne hP hz_pos ↦ ?_⟩
  · -- `Y` acts by `Y ⊗ 1`; compare the two actions on the matrix units.
    refine isDerivedAction_detTwist (kroneckerBilinear.flip 1) 1
      (ext_linearMap ℂ fun a b ↦ LinearMap.ext_ring ?_) fun Y ↦ ?_
    · suffices h_unit : (FockDualPair.std ε ε' γ γ').oscRows.E a b =
          weilDeriv (pairSign 1 ε ε') (single a b 1 ⊗ₖ 1) +
            (γ : ℂ) • (single a b (1 : ℂ)).trace • 1 by
        simpa [GlModule.E, kroneckerBilinear] using h_unit
      rw [weilDeriv_single_kronecker_one]
      refine LinearMap.ext fun Q ↦ ?_
      obtain rfl | h_ne := eq_or_ne a b <;>
        simp [oscRows, oscRowsUnit, GlModule.E, smul_eq_C_mul, *]
    · simp [coe_pairHom, kroneckerBilinear]
  · -- `z ⊗ 1` is positive definite and keeps the columns.
    refine fockInner_detTwist_pos Prod.snd hP_ne hz_pos ?_ (fun i j hij ↦ ?_) ?_
    · simpa [coe_pairHom] using hz_pos.kronecker (PosDef.one (n := C))
    · simp [coe_pairHom, one_apply_ne hij]
    · rintro ⟨a, c⟩ ⟨b, -⟩ rfl h_sign
      exact hP a b c (by simpa [pairSign] using h_sign)

/-- For finite R, C with signs ε, ε′, let U(ε′) act on R × C matrices by x ↦ xg⁻¹ (`pairHom ε ε'` at
(g, 1)). On the Fock space with sign ε_r ε′_c at the entry (r, c), the representation
π : g ↦ (det g)^γ′ ω(x ↦ xg⁻¹) (`detTwist`), with ω = `New.Fock.realWeil`, is a `New.OscillatorRep`
for the data `New.FockDualPair.std` with rows and columns exchanged by `swap`: it is unitary, its
derivative is the column action with constant γ′ + |R|, and ⟨v_P, π(z) v_P⟩ > 0 for positive
definite z and nonzero P satisfying `IsTermwiseHarmonic` for the exchanged data. -/
lemma oscillatorRep_detTwist_inl (γ γ' : ℤ) :
    OscillatorRep (FockDualPair.std ε ε' γ γ').swap
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by
  refine ⟨isUnitaryRep_detTwist fun {z} ↦ (norm_pairHom_le ε ε' z 1).trans_eq (mul_comm _ _), ?_,
    fun P z hP_ne hP hz_pos ↦ ?_⟩
  · -- `Y` acts by `-(1 ⊗ Yᵀ)`; compare the two actions on the matrix units.
    refine isDerivedAction_detTwist
      (-kroneckerBilinear 1 ∘ₗ (transposeLinearEquiv C C ℂ ℂ).toLinearMap) (-1)
      (ext_linearMap ℂ fun a b ↦ LinearMap.ext_ring ?_) fun Y ↦ ?_
    · suffices h_unit : (FockDualPair.std ε ε' γ γ').swap.oscRows.E a b =
          -weilDeriv (pairSign 1 ε ε') (1 ⊗ₖ single b a 1) +
            (γ' : ℂ) • (single a b (1 : ℂ)).trace • 1 by
        simpa [GlModule.E, kroneckerBilinear] using h_unit
      rw [weilDeriv_one_kronecker_single, swap_oscRows_E]
      -- The commutation relations `canonical_commutation` shift `γ'` by `card R`.
      refine LinearMap.ext fun Q ↦ ?_
      obtain rfl | h_ne := eq_or_ne a b <;>
        simp [glOp, add_comm, smul_eq_C_mul, Finset.sum_add_distrib,
          canonical_commutation, *]
    · simp [coe_pairHom, exp_neg, kroneckerBilinear]
  · -- `1 ⊗ z⁻¹ᵀ` is positive definite and keeps the rows.
    refine fockInner_detTwist_pos Prod.fst hP_ne hz_pos ?_ (fun i j hij ↦ ?_) ?_
    · simpa [coe_pairHom] using (PosDef.one (n := R)).kronecker hz_pos.inv.transpose
    · simp [coe_pairHom, one_apply_ne hij]
    · rintro ⟨r, a⟩ ⟨-, b⟩ rfl h_sign
      exact hP a b r (by simpa [pairSign] using h_sign)

/-- For finite R, C with signs ε, ε′, consider the Fock space of R × C matrices, with sign ε_r ε′_c
at the entry (r, c). The representations h ↦ (det h)^γ ω(x ↦ hx) of U(ε) and g ↦ (det g)^γ′
ω(x ↦ xg⁻¹) of U(ε′) (`detTwist` along `pairHom ε ε'`), with ω = `New.Fock.realWeil`, form a
`New.OscillatorPair`. That is, they commute, and each is a `New.OscillatorRep`: the first for the
data below, the second for their `swap` (rows and columns exchanged). The data are
`New.FockDualPair.std` (sign 1, constants γ and γ′ + |R|). For this data E_ab acts on the rows by
∑_c raiseOp(a,c) lowerOp(b,c) + γ δ_ab and on the columns by −∑_r raiseOp(r,b) lowerOp(r,a) + γ′
δ_ab. -/
lemma oscillatorPair_detTwist {γ γ' : ℤ} :
    OscillatorPair (FockDualPair.std ε ε' γ γ')
      (detTwist ((pairHom ε ε').comp (MonoidHom.inr (USign ε') (USign ε))) γ)
      (detTwist ((pairHom ε ε').comp (MonoidHom.inl (USign ε') (USign ε))) γ') := by
  refine ⟨oscillatorRep_detTwist_inr γ γ', oscillatorRep_detTwist_inl γ γ', fun h g ↦ ?_⟩
  have h_comm : ((1, h) : USign ε' × USign ε) * (g, 1) = (g, 1) * (1, h) := by simp
  simp [commute_iff_eq, mul_comm, ← map_mul, smul_smul, h_comm]

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsSchwartzBruhat end GRHReadable.New.IsSchwartzBruhat
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data named by Schwartz–Bruhat functions: Heisenberg laws, transport, Weil action

Let S be a set of finite places disjoint from its conjugate S̄. A Schwartz–Bruhat function Ψ above S
names an operator `V.schrodingerOp S Ψ` on 𝒮(V). The box function names the projection P^S =
`New.Space.projOn` S. Its translates name Heisenberg translates ϱ(αy₊) P^S of it, with α the finite
idele of `New.WeilData`. Naming is compatible with products of data. For general g, Ψ is composed
with g_f⁻¹ and the vector also changes.

## Main definitions and results

* `New.Space.schrodingerOp`: sends ∑ c_y (translate of the indicator by y) to the operator ∑ c_y
  ϱ(αy₊) P^S, with y₊ the part of y above S ∪ S̄ and P^S = `New.Space.projOn` S.
* `New.Space.rho_schrodingerOp`: naming is equivariant for the Heisenberg operators of the parts of
  vectors above S ∪ S̄.
* `New.Space.dataInner_schrodingerOp`: the inner product of two named vectors factors.
* `New.Space.schrodingerOp_union`: for disjoint `S`, `T` with `S ∪ T` disjoint from its conjugate, a
  product of functions names the composite.
* `New.Space.omega_schrodingerOp`: for any `g`, `ω g (schrodingerOp Ψ f) = schrodingerOp (Ψ ∘ g_f⁻¹)
  u`, where `u` is `ω g` applied to the name of the box function composed with `g_f`, and `u` is
  fixed by `V.projOn S`.
* `New.Space.omega_schrodingerOp_of_mem_supportedOn`: `g` supported on `S ∪ S̄` acts by
  `Ψ ↦ Ψ ∘ g⁻¹`, times the conjugate of `New.chiAdelic` at the `S`-part of `det g`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.ϱ`: the Heisenberg operator of an adelic vector `y` on `𝒮 V`.
* `New.Space.projOn`: the operator P^S on 𝒮(V), the mean over y in Ô^n of the finite Heisenberg
  operators `New.Space.finHeisenbergOp` at the part of y above S ∪ S̄ (`S.conjClosure`).
* `New.localInner`: the integral of conj(Ψ) Ψ′ over the finite adelic vectors integral off S,
  normalised so that Ô^n has mass one.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Naming vectors by Schwartz–Bruhat functions at split places

Transfer from the Schrödinger model at a set S of finite places to the space 𝒮(V) of the Weil
representation. The Heisenberg group acts on functions above S by `New.schrodingerAct`. For S
disjoint from its conjugate, a Schwartz–Bruhat function above S (`New.IsSchwartzBruhat`) is a
combination of translates of the indicator `New.boxIndicator` of the vectors integral on S.

`New.idem` S is the idempotent of S in the finite adeles. `New.finVec` y is the adelic vector with
finite part αy and zero real part.
-/

namespace New.Space

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ Ψ' : (n → 𝔸f E) → ℂ}

include hS

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

attribute [local simp] _root_.GRHReadable.New.Space.schrodingerOp_schrodingerAct_boxIndicator
attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- For a set S of finite places disjoint from its conjugate, the indicator of the vectors
integral at all places of S names the operator P^S = `New.Space.projOn` S. -/
lemma schrodingerOp_boxIndicator : V.schrodingerOp S (boxIndicator n S) = V.projOn S := by
  simpa [schrodingerAct, ← heisenbergRep_right_rho] using
    funext (V.schrodingerOp_schrodingerAct_boxIndicator hS 0)

end New.Space

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.GRHReadable.New.Space _root_.GRHReadable.New.Heisenberg

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V : Space E n s} {V₁ : Space E n₁ s₁} {V₂ : Space E n₂ s₂}
  {S : Set (FinPlace E)} {Ψ : (n₁ → 𝔸f E) → ℂ} {Ψ' : (n₂ → 𝔸f E) → ℂ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

/-- For any set `S` of finite places and any function `Ψ`, the operator `V.schrodingerOp S Ψ` maps
the finite part `V.finitePart` (the span of the finite Heisenberg translates of the vacuum) into
itself: if `f` lies in `V.finitePart`, so does `V.schrodingerOp S Ψ f`. -/
lemma Space.schrodingerOp_mem_finitePart_of_mem (S : Set (FinPlace E)) (Ψ : (n → 𝔸f E) → ℂ)
    {f : 𝒮 V} (h : f ∈ V.finitePart) :
    V.schrodingerOp S Ψ f ∈ V.finitePart := by
  simp [schrodingerOp, heisenbergCombination, sum_smul_mem, rho_finVec_mem_finitePart,
    projOn_mem_finitePart h, Finsupp.sum]

/-- `New.Space.schrodingerOp_mem_finitePart_of_mem`, with the membership of `f` in `V.finitePart` as
a default argument proved by `simp`. -/
lemma Space.schrodingerOp_mem_finitePart (S : Set (FinPlace E)) (Ψ : (n → 𝔸f E) → ℂ) {f : 𝒮 V}
    (h : f ∈ V.finitePart := by simp [funext_iff, finVec]) :
    V.schrodingerOp S Ψ f ∈ V.finitePart :=
  Space.schrodingerOp_mem_finitePart_of_mem S Ψ h

end New

/-! ## The Weil action on names and names over disjoint sets of places -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Finset _root_.Finset

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (n := n) S Ψ]

omit [WeilData E] in
/-- The finite parts of the entries of `g.adeleMatrix` are the entries of the finite component
`g.snd`. -/
lemma map_snd_adeleMatrix (g : G E s) :
    g.adeleMatrix.map (fun a : 𝔸 E ↦ a.2) = ((↑g.snd : GL n (𝔸f E)) : Matrix n n (𝔸f E)) :=
  Matrix.ext fun _ _ ↦ rfl

end New.Space

end
end GRHReadable
end


