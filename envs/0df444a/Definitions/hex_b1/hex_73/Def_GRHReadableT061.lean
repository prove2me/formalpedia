-- Prove2me | Definitions.hex_b1.hex_73.Def_GRHReadableT061
-- name    : GRHReadableT061
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:19:43.850451+00:00
-- url     : https://prove2.me/theorems/b173ce95-1dbc-53ca-8ebf-3a61df5ff7cf
-- title:
--   Definitions bundle GRHReadableT061 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 124 declarations of that development: 20 definitions, 1 inductive type or structure, 1 instance and 102 theorems. The definitions and types are `GRHReadable.New.Space.Splitting`, `GRHReadable.New.Space.Splitting.ActsOnFrame`, `GRHReadable.New.Space.Splitting.IsAdapted`, `GRHReadable.New.Space.Splitting.IsMixedLaw`, `GRHReadable.New.Space.Splitting.frameAt`, `GRHReadable.New.Space.Splitting.iAdelic`, `GRHReadable.New.Space.Splitting.iCoord`, `GRHReadable.New.Space.Splitting.kAdelic`, `GRHReadable.New.Space.Splitting.kCoord`, `GRHReadable.New.Space.Splitting.lAdelic`, `GRHReadable.New.Space.Splitting.lCoord`, `GRHReadable.New.Space.Splitting.levi`, `GRHReadable.New.Space.Splitting.radicalCentre`, `GRHReadable.New.Space.Splitting.radicalElement`, `GRHReadable.New.Space.Splitting.realMatrix`, `GRHReadable.New.Space.entireTheta`, `GRHReadable.New.Variety.cosetFn`, `GRHReadable.New.Weight`, `GRHReadable.New.conjGal`, `GRHReadable.New.conjPlace`, `GRHReadable.New.weylNormSq`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Landherr`, `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.ClassField.Global.CMSplittingCharacters`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.ProductsAndTransport`, `Lib.Weil.MixedModel.IsotropicSplitting`, `Lib.Weil.MixedModel.RealTheta`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045` and `GRHReadableT046` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT076`, `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT079`, `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT082`, `GRHReadableT083`, `GRHReadableT084`, `GRHReadableT087`, `GRHReadableT088`, `GRHReadableT089` and `GRHReadableT090`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

lemma IsForm.isBoundedMeasurable (hF : V.IsForm e F) : IsBoundedMeasurable F :=
  .of_continuous hF.bounded hF.continuous

end Space

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

section Growth

open _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F M : G E s → ℂ} {B : ℕ} {K : Set (G E s)}

/-! ### The height -/

/-- The height is at least 1, as the first minimum is cut off at 1. -/
theorem one_le_height (g : G E s) : 1 ≤ V.height g :=
  (one_le_inv₀ (V.move g).firstMinimum_pos).mpr firstMinimum_le_one

@[simp]
theorem height_pos (g : G E s) : 0 < V.height g := one_pos.trans_le (one_le_height g)

/-! ### Rapidly decaying functions -/

end New.Space

end Growth

/-! ## Rapid decay on definite spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- Here `Ω` is the fixed algebraic closure of ℚ into which `E` is embedded, and `cmConj` is the
chosen element of Gal(Ω/ℚ). The lemma says `cmConj` is a complex conjugation: for some embedding
`j : Ω → ℂ`, `j (cmConj x)` is the complex conjugate of `j x` for all `x`. -/
lemma isComplexConj_cmConj : IsComplexConj cmConj :=
  (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose_spec

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

/-- The chosen complex conjugation `cmConj` of `Ω` is an involution. -/
@[simp]
lemma cmConj_cmConj (x : Ω) : cmConj (cmConj x) = x := by
  rw [← AlgEquiv.mul_apply, isComplexConj_cmConj.mul_self, AlgEquiv.one_apply]

/-- On the CM field `E ⊆ Ω`, the chosen complex conjugation `cmConj` of `Ω` restricts to the complex
conjugation `star` of `E`. -/
@[simp]
lemma cmConj_algebraMap (x : E) : cmConj (algebraMap E Ω x) = algebraMap E Ω (star x) := by
  -- Compare both sides under a complex embedding `j` that turns `cmConj` into complex conjugation.
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ y : Ω, j (cmConj y) = star (j y) := isComplexConj_cmConj
  have h_star : j (algebraMap E Ω (star x)) = star (j (algebraMap E Ω x)) :=
    map_star_complex (j.comp (algebraMap E Ω)) x
  exact j.injective (by rw [hj, h_star])

/-- The endomorphism `g ↦ c g c` of `Gal(Ω/E)`, where `c` is the chosen complex conjugation
`New.cmConj`. -/
def conjGal : Gal(Ω/E) →* Gal(Ω/E) :=
  MonoidHom.mk' (fun g ↦ { cmConj * g.restrictScalars ℚ * cmConj with commutes' := by simp })
    (by aesop)

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# CM fields: complex conjugation, invariant ideles and splitting characters

This file treats a CM field `L` over its maximal real subfield `L⁺`. The chosen complex conjugation
`c = New.cmConj` of `Ω` acts on the Galois group `Gal(Ω/E)` of a CM field `E` by `g ↦ c g c`, and on
the places of `Ω`.

## Main definitions and results

* `New.Cohomology.upsilon_eq_quadraticIdeleChar`: on the ideles fixed by conjugation (the ideles of
  `L⁺`), a splitting character is the quadratic character `η` of `L/L⁺`
  (`New.Cohomology.quadraticIdeleChar`), which is `1` on the ideles `a z z̄` with `a = ā`
  (`New.Cohomology.IsRealTimesNorm`) and `-1` on the others.
* `New.nonempty_splittingChar`: a splitting character exists when `E` contains a primitive 5040-th
  root of unity and every root of unity of `E` is `δ / δ̄` for a unit `δ` of `𝓞 E` with
  `∏ w, Φ w δ = 1`.
* `New.artinMap_star`, `New.IsPlaceOver.conjPlace_star`, `New.IsFrob.conjPlace_conjGal`,
  `New.conjGal_mem_inertiaGroup_iff`: conjugation is compatible with the Artin map, places,
  Frobenius elements and inertia.
* `New.IsFromU1.apply_idOrConjInv`, `New.IsFromU1.eq_one_of_mem_decompGroup`,
  `New.IsFromU1.eq_one_of_mem_inertiaAbove`: a character `χ` with `χ (Art x) = η (x / x̄)`
  (`New.IsFromU1 S I χ`) is invariant under `g ↦ (c g c)⁻¹`, trivial on decomposition groups above
  `S` and unramified outside `I` and its conjugates.

Notions from other files:
* `New.SplittingChar L`: a unitary Hecke character `υ` of `L` with `υ x̄ = (υ x)⁻¹` that is
  `∏ τ, x_τ / |x_τ|` on the ideles whose finite part is a unit; `υ.atUniformizer w` is its value at
  the chosen uniformiser at the finite place `w`.
* `New.Ω`: an algebraic closure of `ℚ`; the fields `E` with a Galois group `Gal(Ω/E)` carry an
  embedding in it (`New.EmbeddedNumberField`).
* `New.IsFromU1 S I χ`: `χ` is locally constant and `χ (Art x) = η (x / x̄)` for a character `η` of
  the finite ideles that is trivial on `Eˣ` and on the ideles that are units off `S ∪ S̄` and `≡ 1`
  at the places of `I` off `S ∪ S̄`.

## Relation to the literature

Known result: Type A₀ Hecke characters and extension of a CM field's quadratic character. The
results on `New.IsFromU1` concern characters of the norm-one torus of a CM field that are tamely
ramified off `S ∪ S̄`. A splitting character extends the quadratic character and is everywhere
unramified of weight one; such an extension exists under the hypotheses of
`New.nonempty_splittingChar`, but not for every CM field. Source: A. Weil, On a certain type of
characters of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956);
exposition A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.

See also `Lib.ClassField.Global.AlbertBrauerHasseNoether` and `Lib.ClassField.Places.LocalFields`.
-/

/-!
## Invariant ideles and splitting characters at inert places

Here `L⁺ = maximalRealSubfield L`, `star` (written `z ↦ z̄`) is complex conjugation on `L`, its
finite adeles `𝔸f L` and its places, `New.CMType` chooses an embedding `Φ w` for each infinite
place `w`, `New.principalIdele` is the diagonal map to the finite ideles, `adeleNorm K L` is the
norm of finite adeles from `L` to `K`, and `finAdeleIncl K L` is base change of finite adeles from
`K` to `L`. For a character `χ` of `Gal(Ω/L⁺)`, `abelianLift χ (artinMap _ b)` is its value at
the Artin symbol of the finite idele `b`, and `IsProGalois (ker χ) L Ω` says that `χ` cuts out
`L`: its kernel is `Gal(Ω/L)`. Finally `0 < c` for `c : ℂ` means that `c` is a positive real
number.
-/

/-!
## Existence of a splitting character

`New.nonempty_splittingChar` constructs a splitting character `New.SplittingChar E` of a CM field
`E` that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`) and in which every
root of unity is `δ / δ̄` for a unit `δ` of `𝓞 E` with `∏ w, Φ w δ = 1`.

The adeles `New.𝔸 E` have one factor `ℂ` for each infinite place, in which `E` is embedded by the
chosen embedding `Φ w` of `New.CMType`.
-/

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

@[simp, grind =]
lemma star_mem_placesDividing {T : ℕ} : star v ∈ placesDividing E T ↔ v ∈ placesDividing E T := by
  simp [placesDividing]

/-! ### Conjugation on the Galois group and on places -/

@[simp]
lemma conjGal_conjGal : conjGal (conjGal g) = g := by
  ext
  simp [conjGal]

/-- The chosen complex conjugation `c` intertwines `g^c = c g c` with `g`: `c (g^c x) = g (c x)`. -/
lemma cmConj_conjGal_smul (x : Ω) : cmConj.toRingHom (conjGal g • x) = g • cmConj.toRingHom x :=
  -- by definition `conjGal g • x = c (g (c x))`, and `c (c z) = z`
  cmConj_cmConj _

@[fun_prop]
lemma continuous_conjGal : Continuous (conjGal (E := E)) :=
  continuous_of_equivariant_emb _ cmConj_conjGal_smul

@[simp]
lemma cyclotomicChar_conjGal : cyclotomicChar Ω ℓ (conjGal g) = cyclotomicChar Ω ℓ g :=
  cyclotomicChar_eq_of_equivariant ℓ (cmConj_conjGal_smul g)

/-- The conjugate place: the preimage of the valuation subring A of Ω under the chosen complex
conjugation. -/
noncomputable def conjPlace (A : ClosurePlace) : ValuationSubring Ω := A.comap cmConj.toRingHom

variable {g}

@[simp]
lemma conjPlace_conjPlace : conjPlace (conjPlace A) = A := by
  ext
  simp [conjPlace]

/-- Conjugation maps a Frobenius element of exponent `q` at the place `A` to one at the conjugate
place. -/
lemma IsFrob.conjPlace_conjGal {q : ℕ} (hg : IsFrob A q g) :
    IsFrob (conjPlace A) q (conjGal g) :=
  map cmConj_conjGal_smul hg

/-- Let E be a CM field, g in Gal(Ω/E) and c the chosen complex conjugation. Then g^c = cgc lies
in the inertia group of the conjugate place of A if and only if g lies in the inertia group
of A. -/
@[simp]
lemma conjGal_mem_inertiaGroup_iff :
    conjGal g ∈ inertiaGroup Gal(Ω/E) (conjPlace A) ↔ g ∈ inertiaGroup Gal(Ω/E) A := by
  -- inertia is the case `q = 1` of `IsFrob.conjPlace_conjGal`; both conjugations are involutions
  refine ⟨fun hg ↦ ?_, IsFrob.conjPlace_conjGal⟩
  have h_frob : IsFrob (conjPlace (conjPlace A)) 1 (conjGal (conjGal g)) :=
    IsFrob.conjPlace_conjGal hg
  rwa [conjPlace_conjPlace, conjGal_conjGal] at h_frob

/-! ### Characters that come from U(1) -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/

section UnitaryHassePrinciple

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.ComplexOrder _root_.NumberField.ComplexEmbedding _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

open scoped _root_.Classical in
/-- A normal matrix over a CM field (one commuting with its conjugate transpose) is killed by
the radical of its characteristic polynomial. -/
@[simp]
lemma aeval_radical_charpoly [IsCMField E] {M : Matrix n n E} [IsStarNormal M] :
    aeval M (radical M.charpoly) = 0 := by
  -- The value `N` of the radical at `M` is nilpotent (Cayley–Hamilton) and commutes with `Nᴴ`, so
  -- the trace of `Nᴴ * N` is nilpotent, hence zero; under a complex embedding it is the sum of the
  -- squared norms of the entries of `N`.
  set N : Matrix n n E := aeval M (radical M.charpoly)
  obtain ⟨k, hk⟩ := exists_dvd_radical_self_pow M.charpoly_monic.ne_zero
  have h_nil : IsNilpotent N := ⟨k, by simpa [aeval_self_charpoly] using map_dvd (aeval M) hk⟩
  have h_trace : (Nᴴ * N).trace = 0 := (isNilpotent_trace_of_isNilpotent
    ((commute_conjTranspose_aeval M).isNilpotent_mul_left h_nil)).eq_zero
  simpa [AddMonoidHom.map_trace, conjTranspose_map _ (map_star_complex _), ← ext_iff,
    trace_conjTranspose_mul_self_eq_zero_iff] using congrArg (Φ Classical.ofNonempty) h_trace

end New

end UnitaryHassePrinciple
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.Circle _root_.Circle _root_.Complex
open scoped _root_.Classical

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-! ### The theta functional of the standard space -/

variable {n' : Type _} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

namespace Space

/-! ### The choice of the theta functional of `V` -/

lemma theta_eq_rawTheta : V.θ = V.rawTheta := by
  ext
  simp [θ]

/-! ### Local operators -/

end Space

end New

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

instance instContinuousEval𝒮Forall𝔸Complex : ContinuousEval (𝒮 V) (n → 𝔸 E) ℂ := ⟨V.rawTheta.cont.comp (by fun_prop)⟩

/-- Quasi-periodicity under rational vectors: for γ in E^n with adelic vector γ′ = `V.vecAtPoint γ`
(that is, x⁻¹γ for the point x of `V`) and any adelic x, we have β(γ′, x) f(γ′ + x) = f(x), where
f(x) = θ(ϱ(x)f). Here β(x, y) = ψ(½ȷ h(y, x)) is the bicharacter of the Heisenberg datum
`adelicHeisenberg E s`, and h is the hermitian form with matrix `stdForm E s`. -/
lemma apply_vecAtPoint_add (γ : n → E) (x : n → 𝔸 E) :
    (adelicHeisenberg E s).β (V.vecAtPoint γ) x * f (V.vecAtPoint γ + x) = f x := by
  -- The left side is `V.rawTheta (V.ϱ (V.vecAtPoint γ) (V.ϱ x f))`, and `V.rawTheta` is invariant
  -- under the operators of rational vectors.
  obtain ⟨h_inv, -⟩ := V.isThetaFunctional_rawTheta
  rw [← rho_apply]
  exact h_inv _ ⟨γ, rfl⟩ _

/-- For `f : 𝒮 V` and `y : n → 𝔸 E`, the theta functional `V.θ` takes the Heisenberg translate
`V.ϱ y f` of `f` by `y` to the value `f y`. -/
lemma theta_rho : V.θ (V.ϱ y f) = f y := by simp

/-- A theta function is bounded by the norm of the theta functional times the norm of `f`. -/
lemma norm_apply_le : ‖f x‖ ≤ ‖V.θ‖ * ‖f‖ := by
  simpa [Heisenberg.Rep.norm_map] using V.θ.le_opNorm (V.ϱ x f)

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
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

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.stdLattice _root_.Prod _root_.GRHReadable.New.Weil

variable (E : Type _) [Field E] [CMType E] [WeilData E] {n : Type _} [DecidableEq n]
  (p : Type _) [Fintype p] [DecidableEq p] {m q : Type _} [DecidableEq q] [Fintype m]

variable {E p}

lemma signs_comp_refl {m : Sort*} {t : m → ℤˣ} : t ∘ Equiv.refl m = t := rfl

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
/-- The inverse `x⁻¹` of the adelic frame of hyperbolic space is orthonormal at infinity and
integral. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace_x_inv :
    IsOrthoIntegral (hyperbolicSpace E p).x⁻¹.val := by
  have h_half : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  refine ⟨fun w ↦ ?_, ?_⟩
  · simp [hyperbolicSpace, ← map_inv, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, ← mul_inv,
      ← Complex.ofReal_mul, ite_add_ite, h_half, eq_comm]
  · simp [hyperbolicSpace, ← map_inv, ite_mem, star_mem_Ô, traceOneAdele_mem, mul_mem,
      Matrix.one_apply]

namespace Exchange.IsOrthoIntegral

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
omit [WeilData E] in
lemma one [Fintype n] :
    IsOrthoIntegral (1 : Matrix n n (𝔸 E)) := by aesop (add simp Matrix.one_apply)

variable {A : Matrix m n (𝔸 E)} (hA : IsOrthoIntegral A)

include hA

section

omit [WeilData E]

/-- The first half of `IsOrthoIntegral A`: `A_wᴴ A_w = 1` at each infinite place `w`, where `A_w` is
the complex matrix `A.map (evalInf w)`. -/
lemma conjTranspose_map_mul_map (w : InfinitePlace E) :
    (A.map (evalInf w))ᴴ * A.map (evalInf w) = 1 := hA.left w

/-- The second half of `IsOrthoIntegral A`: every entry of `A` has its finite part in `Ô E`. -/
lemma snd_mem_Ô (i : m) (k : n) : (A i k).2 ∈ Ô E := hA.right i k

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
/-- A product of matrices orthonormal at infinity and integral is again such. -/
lemma mul [Fintype n]
    {B : Matrix n q (𝔸 E)} (hB : IsOrthoIntegral B) : IsOrthoIntegral (A * B) := by
  refine ⟨fun w ↦ ?_, fun i k ↦ ?_⟩
  · -- Evaluation at `w` is multiplicative, and `Bᴴ Aᴴ A B = Bᴴ B = 1`.
    rw [Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.map _)ᴴ,
      hA.conjTranspose_map_mul_map w, Matrix.one_mul, hB.conjTranspose_map_mul_map w]
  · -- The finite part of an entry of `A * B` is a sum of products of integral finite parts.
    simp [Matrix.mul_apply, snd_sum, sum_mem, mul_mem, hA.snd_mem_Ô, hB.snd_mem_Ô]

omit [DecidableEq p] in
/-- A block sum of matrices orthonormal at infinity and integral is again such. -/
lemma block_diag {B : Matrix p q (𝔸 E)} (hB : IsOrthoIntegral B) :
    IsOrthoIntegral (fromBlocks A 0 0 B) := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · -- At `w` the matrix is block diagonal with the blocks `A_w` and `B_w`.
    simp [fromBlocks_map, fromBlocks_conjTranspose, fromBlocks_multiply,
      hA.conjTranspose_map_mul_map w, hB.conjTranspose_map_mul_map w]
  · -- Each entry is an entry of `A`, an entry of `B`, or zero.
    simp [Sum.forall, hA.snd_mem_Ô, hB.snd_mem_Ô]

/-- If `B = A.submatrix id e * C`, that is, the matrix of the columns `e j` of `A` times `C`, where
`e` is injective, and `A` and `C` are orthonormal at infinity and integral, then so is `B`. -/
lemma of_eq_submatrix_mul_of_injective {C : Matrix p q (𝔸 E)} (e : p → n)
    (h_injective : e.Injective) (hC : IsOrthoIntegral C) {B : Matrix m q (𝔸 E)}
    (h_eq : B = A.submatrix id e * C) : IsOrthoIntegral B := by
  -- Selecting distinct columns of `A` keeps them orthonormal and integral: at `w` the Gram matrix
  -- of the chosen columns is the `(e, e)` block of that of `A`, which is `1` as `e` is injective.
  have h_cols : IsOrthoIntegral (A.submatrix id e) := by
    refine ⟨fun w ↦ ?_, fun i j ↦ hA.snd_mem_Ô i (e j)⟩
    rw [← submatrix_map, conjTranspose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id,
      hA.conjTranspose_map_mul_map w, submatrix_one e h_injective]
  subst h_eq
  exact h_cols.mul hC

end

end Exchange.IsOrthoIntegral

end New

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

section Splitting

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (g : G E s)

/-- An element `g` of the adelic unitary group preserves the standard form: `gᴴ S g = S`, with
`S = stdForm E s`. -/
lemma G.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix :
    g.adeleMatrixᴴ * stdForm E s * g.adeleMatrix = stdForm E s := g.toUnitary.prop

omit [IsCMField E] in
/-- The standard form `S = stdForm E s` is its own inverse: `S (S a) = a`. -/
@[simp]
lemma stdForm_mul_stdForm_mul (a : Matrix n n₁ (𝔸 E)) : stdForm E s * (stdForm E s * a) = a := by
  simp [← Matrix.mul_assoc]

end

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} (g : G E s) {V₁ : Space E n₁ s₁} (V : Space E n s)

/-- For a matrix `i` over `E`, its adelic form `V.ratMap V₁ i = x⁻¹ i x₁`, with `x`, `x₁` the adelic
frames of `V`, `V₁`, sends the adelic vector `x₁⁻¹ y` of a rational vector `y` to the adelic
vector `x⁻¹ (i y)`. -/
lemma Space.ratMap_mulVec_vecAtPoint (i : Matrix n n₁ E) (y : n₁ → E) :
    V.ratMap V₁ i *ᵥ V₁.vecAtPoint y = V.vecAtPoint (i *ᵥ y) := by
  simp [ratMap, vecAtPoint, comp_def, RingHom.map_mulVec]

/-- For matrices `A`, `B` over `E`, the Gram matrix of `x⁻¹ A` and `x⁻¹ B` for the standard form is
the adelic image of the Gram matrix `Aᴴ J B` of `V`; here `x` is the adelic frame of `V`. -/
lemma Space.gram_at_point_eq_map {a b : Type*} (A : Matrix n a E) (B : Matrix n b E) :
    (V.x⁻¹.val * A.map toAdele)ᴴ * stdForm E s * (V.x⁻¹.val * B.map toAdele) =
      (Aᴴ * V.J * B).map toAdele := by
  simp [map_J, Matrix.mul_assoc]

/-- A Gram matrix `Aᴴ J B` of `V`, mapped to the adeles, in the right-bracketed form of a product
of the mapped factors. -/
lemma Space.map_conjTranspose_mul_map_J_mul_map {a b : Type*} (A : Matrix n a E)
    (B : Matrix n b E) :
    Aᴴ.map toAdele * (V.J.map toAdele * B.map toAdele) = (Aᴴ * V.J * B).map toAdele := by
  simp [Matrix.mul_assoc]

/-- `Space.map_conjTranspose_mul_map_J_mul_map` followed by a further factor `X`. -/
lemma Space.map_conjTranspose_mul_map_J_mul_map_mul {a b c : Type*} [Fintype b]
    (A : Matrix n a E) (B : Matrix n b E) (X : Matrix b c (𝔸 E)) :
    Aᴴ.map toAdele * (V.J.map toAdele * (B.map toAdele * X)) = (Aᴴ * V.J * B).map toAdele * X := by
  simp [Matrix.mul_assoc]

variable [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} (V₀ : Space E n₀ s₀)

/-! ### Splittings -/

/-- A Witt decomposition `V = (l E^p ⊕ k E^p) ⊥ i V₀` over `E`: isotropic frames `l`, `k` with
`lᴴ J k = 1`, an isometry `i` from `V₀` orthogonal to both, and `rk V = rk V₀ + 2 p`. -/
structure Space.Splitting (p : Type*) [Fintype p] [DecidableEq p] where
  /-- The frame k, whose columns span one isotropic subspace. -/
  k : Matrix n p E
  /-- The frame l, whose columns span the dual isotropic subspace. -/
  l : Matrix n p E
  /-- The matrix i of the embedding of V₀ into V. -/
  i : Matrix n n₀ E
  /-- `k` is isotropic: `kᴴ J k = 0`. -/
  gram_kk : kᴴ * V.J * k = 0
  /-- `l` is isotropic: `lᴴ J l = 0`. -/
  gram_ll : lᴴ * V.J * l = 0
  /-- `l` and `k` are dual: `lᴴ J k = 1`. -/
  gram_lk : lᴴ * V.J * k = 1
  /-- `i` is an isometry: `iᴴ J i` is the Gram matrix `V₀.J` of `V₀`. -/
  gram_ii : iᴴ * V.J * i = V₀.J
  /-- The image of i is orthogonal to k. -/
  gram_ik : iᴴ * V.J * k = 0
  /-- The image of i is orthogonal to l. -/
  gram_il : iᴴ * V.J * l = 0
  /-- The rank of V is the rank of V₀ plus twice the number of columns of k. -/
  protected card_eq : card n = card n₀ + 2 * card p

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

/-- For a splitting of V, the adelic n×p matrix x⁻¹k, x the adelic frame of V: the isotropic
frame k in standard coordinates. -/
def kAdelic : Matrix n p (𝔸 E) := V.x⁻¹.val * D.k.map toAdele

/-- For a splitting of V, the adelic n×p matrix x⁻¹l, x the adelic frame of V: the isotropic
frame l in standard coordinates. -/
def lAdelic : Matrix n p (𝔸 E) := V.x⁻¹.val * D.l.map toAdele

/-- For a splitting of V over V₀, the adelic matrix ι = x⁻¹ i x₀, with x, x₀ the adelic frames:
the embedding i in standard coordinates. -/
def iAdelic : Matrix n n₀ (𝔸 E) := V.ratMap V₀ D.i

section

omit [WeilData E]

lemma gram_kl : D.kᴴ * V.J * D.l = 1 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_lk, conjTranspose_one]

lemma gram_ki : D.kᴴ * V.J * D.i = 0 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_ik, conjTranspose_zero]

lemma gram_li : D.lᴴ * V.J * D.i = 0 := by
  rw [V.conjTranspose_mul_J_mul_swap, D.gram_il, conjTranspose_zero]

end

attribute [simp high] gram_kk gram_ll gram_lk gram_kl gram_ii gram_ik gram_il gram_ki gram_li

/-- For a splitting, the adelic `p × n` matrix `lAdelicᴴ ε`, with `ε = stdForm E s`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `b`. -/
def kCoord : Matrix p n (𝔸 E) := D.lAdelicᴴ * stdForm E s

/-- For a splitting, the adelic `n₀ × n` matrix `ε₀ iAdelicᴴ ε`, the adjoint of the adelic embedding
`iAdelic` for the standard forms `ε`, `ε₀` of `V`, `V₀`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `w`. -/
def iCoord : Matrix n₀ n (𝔸 E) := stdForm E s₀ * D.iAdelicᴴ * stdForm E s

/-- For a splitting, the adelic `p × n` matrix `kAdelicᴴ ε`, with `ε = stdForm E s`; it sends
`lAdelic a + iAdelic w + kAdelic b` to `a`. -/
def lCoord : Matrix p n (𝔸 E) := D.kAdelicᴴ * stdForm E s

-- The coordinates are dual to the frames: each product is the adelic image of a Gram matrix
-- `Aᴴ J B` of two of `k`, `l`, `i` (`Space.gram_at_point_eq_map`), which a relation of `D` gives.
-- For `iCoord`, the frame `x₀` of `V₀` and the standard form `ε₀` of `V₀` stand on the left;
-- then `x₀ᴴ J₀ x₀ = ε₀` and `ε₀ ε₀ = 1`.

section

omit [WeilData E]

lemma kCoord_mul_kAdelic : D.kCoord * D.kAdelic = 1 := by
  simpa [kCoord, lAdelic, kAdelic, D.gram_lk] using V.gram_at_point_eq_map D.l D.k

lemma kCoord_mul_lAdelic : D.kCoord * D.lAdelic = 0 := by
  simpa [kCoord, lAdelic, D.gram_ll] using V.gram_at_point_eq_map D.l D.l

lemma kCoord_mul_iAdelic : D.kCoord * D.iAdelic = 0 := by
  rw [kCoord, lAdelic, iAdelic, ratMap, ← Matrix.mul_assoc, V.gram_at_point_eq_map, D.gram_li]
  simp

lemma lCoord_mul_kAdelic : D.lCoord * D.kAdelic = 0 := by
  simpa [lCoord, kAdelic, D.gram_kk] using V.gram_at_point_eq_map D.k D.k

lemma lCoord_mul_lAdelic : D.lCoord * D.lAdelic = 1 := by
  simpa [lCoord, kAdelic, lAdelic, D.gram_kl] using V.gram_at_point_eq_map D.k D.l

lemma lCoord_mul_iAdelic : D.lCoord * D.iAdelic = 0 := by
  rw [lCoord, kAdelic, iAdelic, ratMap, ← Matrix.mul_assoc, V.gram_at_point_eq_map, D.gram_ki]
  simp

lemma iCoord_mul_kAdelic : D.iCoord * D.kAdelic = 0 := by
  simp [iCoord, kAdelic, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv,
    Matrix.mul_assoc, V.map_conjTranspose_mul_map_J_mul_map]

lemma iCoord_mul_lAdelic : D.iCoord * D.lAdelic = 0 := by
  simp [iCoord, lAdelic, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv,
    Matrix.mul_assoc, V.map_conjTranspose_mul_map_J_mul_map]

lemma iCoord_mul_iAdelic : D.iCoord * D.iAdelic = 1 := by
  have h_point₀ : V₀.x.valᴴ * (V₀.J.map toAdele * V₀.x.val) = stdForm E s₀ := by
    rw [← Matrix.mul_assoc, V₀.gram_point]
  simp [iCoord, iAdelic, ratMap, ← V.gram_point, conjTranspose_nonsing_inv, Matrix.mul_assoc,
    V.map_conjTranspose_mul_map_J_mul_map_mul, h_point₀]

/-- For a splitting, the three coordinate matrices along k, l and V₀ are dual to the adelic frames
k, l, ι: each times its own frame is the identity, and times either other frame is zero. -/
@[simp]
lemma coord_mul_frame :
    (D.kCoord * D.kAdelic = 1 ∧ D.kCoord * D.lAdelic = 0 ∧ D.kCoord * D.iAdelic = 0) ∧
    (D.lCoord * D.kAdelic = 0 ∧ D.lCoord * D.lAdelic = 1 ∧ D.lCoord * D.iAdelic = 0) ∧
    D.iCoord * D.kAdelic = 0 ∧ D.iCoord * D.lAdelic = 0 ∧ D.iCoord * D.iAdelic = 1 :=
  ⟨⟨D.kCoord_mul_kAdelic, D.kCoord_mul_lAdelic, D.kCoord_mul_iAdelic⟩,
    ⟨D.lCoord_mul_kAdelic, D.lCoord_mul_lAdelic, D.lCoord_mul_iAdelic⟩,
    D.iCoord_mul_kAdelic, D.iCoord_mul_lAdelic, D.iCoord_mul_iAdelic⟩

lemma conjTranspose_kCoord : D.kCoordᴴ = stdForm E s * D.lAdelic := by simp [kCoord]

lemma conjTranspose_lCoord : D.lCoordᴴ = stdForm E s * D.kAdelic := by simp [lCoord]

lemma conjTranspose_iCoord : D.iCoordᴴ = stdForm E s * D.iAdelic * stdForm E s₀ := by
  simp [iCoord, Matrix.mul_assoc]

end

omit [WeilData E] in
/-- The adjoints of the three coordinate matrices, written through the adelic frames and the
standard forms. -/
@[local simp]
lemma conjTranspose_coord :
    D.kCoordᴴ = stdForm E s * D.lAdelic ∧
    D.lCoordᴴ = stdForm E s * D.kAdelic ∧
    D.iCoordᴴ = stdForm E s * D.iAdelic * stdForm E s₀ :=
  ⟨D.conjTranspose_kCoord, D.conjTranspose_lCoord, D.conjTranspose_iCoord⟩

-- The relations above followed by a further factor `X`, in the right-bracketed form that `simp`
-- meets: a coordinate matrix applied to a combination of the columns of one frame gives its
-- coefficients.

section

omit [WeilData E]

lemma kCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.kCoord * (D.kAdelic * X) = X := by simp [← Matrix.mul_assoc, D.kCoord_mul_kAdelic]

lemma iCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.iCoord * (D.kAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.iCoord_mul_kAdelic]

lemma lCoord_mul_kAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.lCoord * (D.kAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.lCoord_mul_kAdelic]

lemma kCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.kCoord * (D.lAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.kCoord_mul_lAdelic]

lemma iCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.iCoord * (D.lAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.iCoord_mul_lAdelic]

lemma lCoord_mul_lAdelic_mul {m : Type*} (X : Matrix p m (𝔸 E)) :
    D.lCoord * (D.lAdelic * X) = X := by simp [← Matrix.mul_assoc, D.lCoord_mul_lAdelic]

lemma kCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.kCoord * (D.iAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.kCoord_mul_iAdelic]

lemma iCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.iCoord * (D.iAdelic * X) = X := by simp [← Matrix.mul_assoc, D.iCoord_mul_iAdelic]

lemma lCoord_mul_iAdelic_mul {m : Type*} (X : Matrix n₀ m (𝔸 E)) :
    D.lCoord * (D.iAdelic * X) = 0 := by simp [← Matrix.mul_assoc, D.lCoord_mul_iAdelic]

-- The pairings of the frames with the standard form are coordinate matrices.

/-- Pairing with `kAdelic` under the standard form is the `l`-coordinate matrix. -/
lemma conjTranspose_kAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.kAdelicᴴ * (stdForm E s * X) = D.lCoord * X := by rw [lCoord, Matrix.mul_assoc]

/-- Pairing with `lAdelic` under the standard form is the `k`-coordinate matrix. -/
lemma conjTranspose_lAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.lAdelicᴴ * (stdForm E s * X) = D.kCoord * X := by rw [kCoord, Matrix.mul_assoc]

/-- Pairing with `iAdelic` under the standard form is the `V₀`-coordinate matrix followed by the
standard form of `V₀`. -/
lemma conjTranspose_iAdelic_mul_stdForm_mul {m : Type*} (X : Matrix n m (𝔸 E)) :
    D.iAdelicᴴ * (stdForm E s * X) = stdForm E s₀ * (D.iCoord * X) := by
  simp [iCoord, ← Matrix.mul_assoc, stdForm_mul_self]

/-- The relations of `New.Space.Splitting.coord_mul_frame` followed by a further factor `X`, in the
right-bracketed form that `simp` meets. The first two groups say that a coordinate matrix applied to
a combination of the columns of one frame gives its coefficients. The last group says that the
pairing with `kAdelic` or `lAdelic` under the standard form is a coordinate matrix, and the pairing
with `iAdelic` is the `V₀` coordinate matrix followed by the standard form of `V₀`. -/
@[simp]
lemma coord_mul_frame_mul {m : Type*} :
    (∀ X : Matrix p m (𝔸 E),
      D.kCoord * (D.kAdelic * X) = X ∧
      D.iCoord * (D.kAdelic * X) = 0 ∧
      D.lCoord * (D.kAdelic * X) = 0 ∧
      D.kCoord * (D.lAdelic * X) = 0 ∧
      D.iCoord * (D.lAdelic * X) = 0 ∧
      D.lCoord * (D.lAdelic * X) = X) ∧
    (∀ X : Matrix n₀ m (𝔸 E),
      D.kCoord * (D.iAdelic * X) = 0 ∧
      D.iCoord * (D.iAdelic * X) = X ∧
      D.lCoord * (D.iAdelic * X) = 0) ∧
    ∀ X : Matrix n m (𝔸 E),
      D.kAdelicᴴ * (stdForm E s * X) = D.lCoord * X ∧
      D.lAdelicᴴ * (stdForm E s * X) = D.kCoord * X ∧
      D.iAdelicᴴ * (stdForm E s * X) = stdForm E s₀ * (D.iCoord * X) :=
  ⟨fun X ↦ ⟨D.kCoord_mul_kAdelic_mul X, D.iCoord_mul_kAdelic_mul X, D.lCoord_mul_kAdelic_mul X,
      D.kCoord_mul_lAdelic_mul X, D.iCoord_mul_lAdelic_mul X, D.lCoord_mul_lAdelic_mul X⟩,
    fun X ↦ ⟨D.kCoord_mul_iAdelic_mul X, D.iCoord_mul_iAdelic_mul X, D.lCoord_mul_iAdelic_mul X⟩,
    fun X ↦ ⟨D.conjTranspose_kAdelic_mul_stdForm_mul X, D.conjTranspose_lAdelic_mul_stdForm_mul X,
      D.conjTranspose_iAdelic_mul_stdForm_mul X⟩⟩

/-- The frames and coordinate matrices of a splitting resolve the identity, so every adelic vector
is the sum of its components along `kAdelic`, `iAdelic` and `lAdelic`. -/
lemma sum_frame_mul_coord_eq_one :
    D.kAdelic * D.kCoord + D.iAdelic * D.iCoord + D.lAdelic * D.lCoord = 1 := by
  -- The block matrices `(kAdelic iAdelic lAdelic)` and `(kCoord; iCoord; lCoord)` have product `1`
  -- in the order coordinates times frames, by `coord_mul_frame`. They are square by `D.card_eq`,
  -- so their product in the other order is `1` too, and that product is the sum in the claim.
  have h_card : card ((p ⊕ n₀) ⊕ p) = card n := by simp +arith [D.card_eq]
  have h_coord_frame : (D.kCoord.fromRows D.iCoord).fromRows D.lCoord *
      (D.kAdelic.fromCols D.iAdelic).fromCols D.lAdelic = 1 := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols]
    simp [coord_mul_frame]
  rwa [mul_eq_one_comm_of_card_eq _ _ _ h_card, fromCols_mul_fromRows,
    fromCols_mul_fromRows] at h_coord_frame

/-- `g` acts on the isotropic frame `k` of the splitting by the matrix `c`: `g k = k c` in adelic
coordinates. -/
@[simp]
abbrev ActsOnFrame (g : G E s) (c : Matrix p p (𝔸 E)) : Prop :=
  g.adeleMatrix * D.kAdelic = D.kAdelic * c

end

/-! ### The Levi subgroup, and composition of splittings -/

/-- The Levi homomorphism `GL_p(𝔸) × G(V₀) → G(V)` of a splitting. The pair `(m, g₀)` goes to the
element that sends the frame `k` to `k m`, the embedded copy `ι` of `V₀` to `ι g₀` and the frame `l`
to `l (m⁻¹)ᴴ`; its matrix is `k m kCoord + ι g₀ iCoord + l (m⁻¹)ᴴ lCoord`. -/
@[local simp]
def levi : GL p (𝔸 E) × G E s₀ →* G E s :=
  MonoidHom.mk'
    (fun x ↦ ofMatrix
      (D.kAdelic * x.fst.val * D.kCoord + D.iAdelic * x.snd.adeleMatrix * D.iCoord +
        D.lAdelic * (x.fst⁻¹).valᴴ * D.lCoord) <| by
      -- The matrix preserves the form: after the cross terms vanish, `sum_frame_mul_coord_eq_one`
      -- is left.
      simp [← Matrix.mul_assoc, conjTranspose_nonsing_inv, Matrix.add_mul, Matrix.mul_add]
      simp [↓conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, Matrix.mul_assoc,
        eq_sub_of_add_eq' D.sum_frame_mul_coord_eq_one, Matrix.mul_sub, Matrix.mul_add])
    fun x y ↦ ext_adeleMatrix <| by
      simp [Matrix.mul_assoc, conjTranspose_nonsing_inv, Matrix.mul_add, Matrix.add_mul]

/-! ### The unipotent radical and the Levi decomposition -/

/-- The unipotent element of `G` with parameters an adelic `n₀ × p` matrix `c` and an adelic `p × p`
matrix `b`. It fixes the frame `k`, sends the embedded copy `ι` of `V₀` to `ι + k cᴴ ε₀` and
the frame `l` to `l − ι c − k (½ j⁻¹ (b + bᴴ) + ½ cᴴ ε₀ c)`, where `ε₀` is the standard form of `V₀`
and `j` the purely imaginary element of the Weil data. Only the hermitian part `z = ½ (b + bᴴ)` of
`b` enters: in the basis `(k, ι, l)` the matrix has the rows `(1, c*, −j⁻¹ z − ½ c* c)`,
`(0, 1, −c)`, `(0, 0, 1)`, with `c* = cᴴ ε₀` the adjoint of `c` for the form of `V₀`. -/
@[local simp]
def radicalElement : G E s :=
  ofMatrix
      (1 - D.iAdelic * c * D.lCoord + D.kAdelic * (cᴴ * stdForm E s₀) * D.iCoord -
        D.kAdelic * (toAdele (2⁻¹ : E) • (toAdele (j⁻¹ : E) • (b + bᴴ) + cᴴ * stdForm E s₀ * c)) *
          D.lCoord) <| by
    -- The matrix preserves the form: the terms in `b + bᴴ` cancel as `star j = -j`, those in
    -- `cᴴ * c` as `2⁻¹ + 2⁻¹ = 1`.
    simp [↓coord_mul_frame_mul, iCoord, lCoord, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_sub]
    match_scalars <;> grind

/-- The unipotent element `radicalElement c b` depends continuously on the pair `(c, b)`. -/
@[fun_prop]
lemma continuous_radicalElement :
    Continuous fun q : Matrix n₀ p (𝔸 E) × Matrix p p (𝔸 E) ↦ D.radicalElement q.fst q.snd := by
  -- The matrix of `radicalElement c b` is a polynomial expression in the entries of `c` and `b` and
  -- their conjugates.
  simp only [G.continuous_iff, radicalElement, adeleMatrix_ofMatrix]
  fun_prop

/-- The Heisenberg group law of the unipotent elements: the parameters `c` add, and the parameters
`b` add with the extra term `j cᴴ ε₀ c'`, where `ε₀` is the standard form of `V₀` and `j` the purely
imaginary element of the Weil data. -/
@[local simp↓]
lemma radicalElement_mul (c' : Matrix n₀ p (𝔸 E)) (b' : Matrix p p (𝔸 E)) :
    D.radicalElement c b * D.radicalElement c' b' =
      D.radicalElement (c + c') (b + toAdele (j : E) • cᴴ * stdForm E s₀ * c' + b') := by
  refine ext_adeleMatrix ?_
  -- Expand both sides in the frames and coordinates, then compare the scalar coefficients of each
  -- term.
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  match_scalars <;> grind

/-! ### The law of the mixed model, and adapted points -/

/-- The law of a mixed Schrödinger model, for maps `T x : 𝒮 V → 𝒮 V₀` with `x` in `𝔸^p`. Write
`y = l a + ι w + k b`, so `a = lCoord y`, `w = iCoord y`, `b = kCoord y`. Then
`T x (ϱ y f) = β (2 x + a) b • ϱ w (T (x + a) f)`, with `β` the bicharacter of
`adelicHeisenberg E 1`: the `l`-part translates `x`, the `k`-part multiplies by a character, and the
`V₀`-part acts on the values. Here `𝒮 V` is the space of the Schrödinger model of `V`, and `V.ϱ y`
is the operator on it of the adelic vector `y`. In the code `2 x + a` is written `x + (x + a)`. -/
abbrev IsMixedLaw (T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀) : Prop :=
  ∀ (x : p → 𝔸 E) (y : n → 𝔸 E) (f : 𝒮 V),
    T x (V.ϱ y f) =
      -- `x + (x + a)` is the sum of the old and the new argument of `T`, where `a = D.lCoord *ᵥ y`
      (adelicHeisenberg E 1).β (x + (x + D.lCoord *ᵥ y)) (D.kCoord *ᵥ y) •
        V₀.ϱ (D.iCoord *ᵥ y) (T (x + D.lCoord *ᵥ y) f)

variable (g : G E s) (t : GL p (𝔸 E))

/-- For `g` in `G` and `t` in `GL_p(𝔸)`, the adelic matrix `g⁻¹ (l (t⁻¹)ᴴ, k t, ι)`, where `l`, `k`,
`ι` are `D.lAdelic`, `D.kAdelic`, `D.iAdelic`, with three column blocks. -/
def frameAt : Matrix n ((p ⊕ p) ⊕ n₀) (𝔸 E) :=
  g⁻¹.adeleMatrix * ((D.lAdelic * t⁻¹.valᴴ).fromCols (D.kAdelic * t.val)).fromCols D.iAdelic

omit [WeilData E] in
/-- The Gram matrix of `frameAt g t` for the standard form: the hyperbolic block `(0, 1; 1, 0)` for
`l` and `k`, and the standard form of `V₀`. -/
lemma gram_frameAt :
    (D.frameAt g t)ᴴ * stdForm E s * D.frameAt g t =
      fromBlocks (fromBlocks 0 1 1 0) 0 0 (stdForm E s₀) := by
  -- `g⁻¹` preserves the form, so only the relations between `k`, `l` and `i` are left.
  refine (U.gram_invariant ..).trans ?_
  aesop (add simp [conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.mul_assoc])

/-- An element `g` of `G` is adapted to `t` in `GL_p(𝔸)` when the matrix `g⁻¹ (l (t⁻¹)ᴴ, k t, ι)`
has orthonormal columns at every infinite place and integral finite entries. -/
def IsAdapted : Prop := IsOrthoIntegral (D.frameAt g t)

/-- Adapted points exist. Let `D` be a Witt decomposition `V = (l E^p ⊕ k E^p) ⊥ i V₀`, where `E` is
a CM field with Weil data, and let `t` be in `GL_p(𝔸)`. Then there are `γ` in `G` and a bijection
`e : (p ⊕ p) ⊕ n₀ ≃ n` of index sets such that: `γ` is adapted to `t` (`γ⁻¹ (l (t⁻¹)ᴴ, k t, i)`,
where `l`, `k`, `i` are the adelic frames `D.lAdelic`, `D.kAdelic`, `D.iAdelic`, has orthonormal
columns at every infinite place and integral finite entries); the signs `s` of `V` reordered by `e`
are `hyperbolicSigns p` followed by `s₀`; and the adelic matrix of `γ` with columns reordered by `e`
equals `((l (t⁻¹)ᴴ, k t) x, i)` (that is, `D.frameAt 1 t` times `x ⊕ 1`), with `x` the adelic frame
of `hyperbolicSpace E p`. -/
lemma exists_isAdapted_and_frame_eq :
    ∃ γ : G E s, D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ ∧
        D.frameAt 1 t * fromBlocks (o := n₀) (hyperbolicSpace E p).x.val 0 0 1 =
          γ.adeleMatrix.submatrix id e := by
  -- The columns `m = ((l (t⁻¹)ᴴ, k t) x, i)`, with `x` the frame of `hyperbolicSpace E p`, have the
  -- Gram matrix of the signs `hyperbolicSigns p ⊕ᵥ s₀`. Sylvester's law of inertia reorders them by
  -- a bijection `e` under which these signs become those of `V`; the reordered `m` is then the
  -- matrix of `γ`.
  let m : Matrix n ((p ⊕ p) ⊕ n₀) (𝔸 E) :=
    D.frameAt 1 t * fromBlocks (hyperbolicSpace E p).x.val 0 0 (1 : Matrix n₀ n₀ (𝔸 E))
  have h_gram : mᴴ * stdForm E s * m = stdForm E (hyperbolicSigns p ⊕ᵥ s₀) := by
    -- The Gram matrix of `frameAt 1 t` is the hyperbolic block plus the standard form of `V₀`,
    -- and the frame `x` of hyperbolic space carries the hyperbolic block to its standard form.
    rw [gram_mul, gram_frameAt]
    simp [← stdForm_sum, ← (hyperbolicSpace E p).gram_point, fromBlocks_conjTranspose,
      fromBlocks_multiply, fromBlocks_map]
  have σ : n ≃ (p ⊕ p) ⊕ n₀ := equivOfCardEq (by simp +arith [D.card_eq])
  let w : InfinitePlace E := Classical.ofNonempty
  have h_gram_w : (m.map (evalInf w))ᴴ * signMatrix s * m.map (evalInf w) =
      signMatrix (hyperbolicSigns p ⊕ᵥ s₀) := by
    simpa [Matrix.map_mul, stdForm, signMatrix, ← conjTranspose_map (evalInf w) (fun _ ↦ rfl)]
      using congrArg (·.map (evalInf w)) h_gram
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm n, ∀ i : n, s (τ i) = (hyperbolicSigns p ⊕ᵥ s₀) (σ i) :=
    sylvester_law_of_inertia (h := (m.map (evalInf w)).submatrix id σ) <| by
      simpa [signMatrix, comp_def, submatrix_mul _ _ σ id _ bijective_id]
        using congrArg (·.submatrix σ σ) h_gram_w
  let e : (p ⊕ p) ⊕ n₀ ≃ n := σ.symm.trans τ
  have h_sign : s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ := funext fun i ↦ by simp [e, hτ]
  have h_form : (m.reindex 1 e)ᴴ * stdForm E s * m.reindex 1 e = stdForm E s := by
    -- Reorder the Gram matrix by `e`; by `h_sign` the result is the standard form of `s`.
    refine (congrArg (Matrix.reindex e e) h_gram).trans ?_
    simp [← h_sign, stdForm, submatrix_diagonal_equiv, Function.comp_def]
  let γ : G E s := ofMatrix (m.reindex 1 e) h_form
  have hγ : m = γ.adeleMatrix.submatrix id e := by simp [γ, Equiv.Perm.one_def]
  -- `frameAt γ t` is `x⁻¹ ⊕ 1` with its rows reordered by `e`.
  have h_frame : D.frameAt γ t = (1 : Matrix n n (𝔸 E)).submatrix id e *
      fromBlocks (hyperbolicSpace E p).x⁻¹.val 0 0 (1 : Matrix n₀ n₀ (𝔸 E)) := by
    have h_cancel : γ⁻¹.adeleMatrix * m = (1 : Matrix n n (𝔸 E)).submatrix id e := by
      rw [hγ, ← G.adeleMatrix_one (s := s), ← inv_mul_cancel γ, G.adeleMatrix_mul,
        submatrix_mul _ _ id id e bijective_id, submatrix_id_id]
    rw [← h_cancel]
    simp [frameAt, m, fromCols_mul_fromBlocks, Matrix.mul_assoc]
  refine ⟨γ, ?_, e, h_sign, hγ⟩
  exact .of_eq_submatrix_mul_of_injective .one e e.injective
    (isOrthoIntegral_hyperbolicSpace_x_inv.block_diag .one) h_frame

/-! ### Rational elements -/

/-- The unipotent element `radicalElement (x₀⁻¹ c) b`, for a matrix `c` over `E`, `x₀` the adelic
frame of `V₀` and `b` an adelic matrix with entries in `E` (hypothesis `hb`), lies in the rational
group `Γ` of `V`. -/
lemma radicalElement_mem_Gamma (c : Matrix n₀ p E) {b : Matrix p p (𝔸 E)}
    (hb : b ∈ ratMatrices E p p) : D.radicalElement (V₀.x⁻¹.val * c.map toAdele) b ∈ V.Γ := by
  obtain ⟨b₀, rfl⟩ : ∃ b₀ : Matrix p p E, b₀.map toAdele = b := hb
  -- In the rational coordinates of V the unipotent element is a matrix over E: the adelic frames
  -- cancel or combine with the standard forms into J and J₀.
  have h_rat : V.x.val *
      (D.radicalElement (V₀.x⁻¹.val * c.map toAdele) (b₀.map toAdele)).adeleMatrix * V.x⁻¹.val =
      (1 - D.i * c * D.kᴴ * V.J + D.k * cᴴ * D.iᴴ * V.J - D.k *
        ((2⁻¹ : E) • ((j : E)⁻¹ • (b₀ + b₀ᴴ) + cᴴ * V₀.J * c)) * D.kᴴ * V.J).map toAdele := by
    simp [map_J, Matrix.map_add, Matrix.map_sub, Matrix.map_smul', iAdelic, ratMap,
      Matrix.mul_assoc, lCoord, kAdelic, conjTranspose_nonsing_inv, iCoord, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact V.mem_Gamma_iff_range.mpr fun i j ↦ ⟨_, (congrFun₂ h_rat i j).symm⟩

omit [WeilData E] in
/-- The adelic frame `k` sends vectors with entries in `E` to rational vectors of `V`. -/
lemma kAdelic_mulVec_mem_ratVectors {b : p → 𝔸 E} :
    b ∈ New.ratVectors E p → D.kAdelic *ᵥ b ∈ V.ratVectors := by
  rintro ⟨a, rfl⟩
  refine ⟨D.k *ᵥ a, ?_⟩
  aesop (add simp [kAdelic, vecAtPoint, comp_def, RingHom.map_mulVec])

end Space.Splitting

end New

end Splitting

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

section SiegelParabolic

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial

variable {E p : Type*} [Field E] [CMType E] [Fintype p]

namespace Space.Splitting

variable [DecidableEq p] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} (D : V.Splitting (stdSpace E Empty) p)

variable {D} {g : U V.J} {a c : Matrix p p E}

/-- If `g k = k a + l c` for a unitary `g`, then `aᴴ c + cᴴ a = 0`, as `g k` is isotropic. -/
lemma conjTranspose_mul_add_eq_zero (hg : g.val.val * D.k = D.k * a + D.l * c) :
    aᴴ * c + cᴴ * a = 0 := by
  have h_gram (X Y : Matrix n p E) (x y : Matrix p p E) :
      (X * x)ᴴ * V.J * (Y * y) = xᴴ * (Xᴴ * V.J * Y) * y := by simp [Matrix.mul_assoc]
  calc aᴴ * c + cᴴ * a
    _ = (D.k * a + D.l * c)ᴴ * V.J * (D.k * a + D.l * c) := by
      simp [Matrix.add_mul, Matrix.mul_add, h_gram, add_comm, -conjTranspose_mul]
    _ = 0 := by rw [← hg, U.gram_invariant, D.gram_kk]

end Space.Splitting

end New

end SiegelParabolic

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.IwasawaDecomposition
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- For an adelic p×p matrix M, the element 1 + k(M − M*)k*ε (k*ε is `H.lCoord`) of the centre of
the unipotent radical of the stabiliser of the span of the isotropic frame k. -/
def radicalCentre : AddChar (Matrix p p (𝔸 E)) (G E s) where
  toFun M := H.radicalElement 0 (-toAdele (j * 2 : E) • M)
  map_zero_eq_one' := ext_adeleMatrix (by simp [radicalElement])
  map_add_eq_mul' := by simp [radicalElement_mul]

@[simp]
lemma adeleMatrix_radicalCentre (M : Matrix p p (𝔸 E)) :
    (H.radicalCentre M).adeleMatrix = 1 + H.kAdelic * (M - Mᴴ) * H.lCoord := by
  -- The scalars cancel because `star j = -j`.
  simp [radicalCentre, radicalElement, smul_smul, ← map_mul, j_ne_zero, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]

@[simp]
lemma radicalCentre_mem {M : Matrix p p (𝔸 E)} (hM : M ∈ ratMatrices E p p) :
    H.radicalCentre M ∈ W.Γ := by
  obtain ⟨a, rfl⟩ := hM
  change H.radicalElement 0 (-toAdele (j * 2 : E) • a.map toAdele) ∈ W.Γ
  simpa only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero] using
    H.radicalElement_mem_Gamma 0 ⟨-(j * 2 : E) • a, Matrix.ext fun i k ↦ by simp⟩

@[fun_prop]
lemma continuous_radicalCentre : Continuous H.radicalCentre := by
  change Continuous fun M : Matrix p p (𝔸 E) ↦ H.radicalElement 0 (-toAdele (j * 2 : E) • M)
  fun_prop

/-! ### The Iwasawa decomposition -/

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

/-- For injective `o`, weights `u τ` that are dominant within the blocks of `ε'` for the order `o`,
and invertible `a`, the function `g ↦ ∏ τ, weightMinors (u τ) (a * g τ)`, a product of principal
minors, is holomorphic of weight `u`: it extends analytically to products `g * b`, with `g` and `b`
block diagonal for `ε'` and `b` triangular, picking up the factor `∏ τ, diagChar (u τ) (b τ)`. -/
theorem isHolOfWeight_weightMinors {u : Φ → n → ℤ} (ho : o.Injective) (a : Matrix n n ℂ)
    (hu : ∀ τ : Φ, IsKDominant ε' o (u τ)) (ha_det : a.det ≠ 0) :
    IsHolOfWeight ε o u (fun g : Φ → USign ε ↦ ∏ τ : Φ, weightMinors (u τ) (a * g τ)) ε' := by
  -- The same formula, read on tuples of matrices, is the extension.
  refine ⟨fun z ↦ ∏ τ, weightMinors (u τ) (a * z τ), fun h b b_borel h_block ↦ ?_⟩
  have det_ah (τ : Φ) : (a * h τ).det ≠ 0 := by simp [ha_det, GeneralLinearGroup.det_ne_zero]
  have det_ahb (τ : Φ) : (a * (h τ * b τ)).det ≠ 0 := by
    simpa [← mul_assoc, det_mul] using mul_ne_zero (det_ah τ) (b_borel τ).2
  have minors_mul (τ : Φ) : weightMinors (u τ) (a * (h τ * b τ)) =
      diagChar (u τ) (b τ) * weightMinors (u τ) (a * h τ) := by
    rw [← mul_assoc, (hu τ).weightMinors_mul_borel ho (det_ah τ) (h_block τ).2 (b_borel τ),
      mul_comm]
  refine ⟨Finset.analyticAt_fun_prod univ fun τ _ ↦ ?_, by simp [minors_mul, prod_mul_distrib]⟩
  exact (analyticAt_weightMinors (det_ahb τ)).comp_of_eq
    (analyticAt_const.mul ((proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).analyticAt _)) rfl

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace New.GL

/-! ### Evaluation vectors and the kernel -/

/-- The kernel `weylKernel n κ y` is the polynomial f(yᵀx) in x, with f the product of leading
minors; here y is the permutation array of `e` (entry 1 at row (τ,a), column `e τ a`, else 0). If
`g τ a b = 0` whenever `e τ a < e τ b`, substituting x ↦ g x in the kernel (`rowSubst g`) scales it
by `∏ g τ a a ^ λ(τ, e τ a)`, with `λ = New.diagramWeight (rankAt n) κ`. -/
lemma rowSubst_weylKernel_permArray (hg_tri : ∀ τ : Φ, (g τ)ᵀ.BlockTriangular (e τ)) :
    rowSubst g (weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ))) =
      (∏ τ : Φ, ∏ a : n τ, g τ a a ^ diagramWeight (rankAt n) κ (τ, e τ a)) •
        weylKernel n κ (permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)) := by
  -- Substituting `g` multiplies the array on the right by the triangular array `t` of the entries
  -- of `g` in the numbering `e`; by `weylKernel_borelMul` this scales the kernel by a monomial in
  -- the diagonal entries. In the product defining `t` the condition selects at most one factor.
  set w : (Σ τ : Φ, n τ) × ℕ → R := permArray fun (τ : Φ) (i : n τ) ↦ (e τ i : ℕ)
  let t (x : Φ × ℕ × ℕ) : R :=
    ∏ τ : Φ, ∏ a : n τ, ∏ b : n τ, if x = (τ, (e τ a : ℕ), (e τ b : ℕ)) then g τ b a else 1
  have h_sub : rowSubst g (weylKernel n κ w) = weylKernel n κ (borelMul fst t w) := by
    have h_tri (τ : Φ) (a b : n τ) (hab : e τ a < e τ b) : g τ a b = 0 := hg_tri τ hab
    rw [weylKernel, rowSubst_rowSubst, weylKernel]
    congr 2
    -- Entrywise, `borelMul` keeps only the entries on one side of the diagonal; the others vanish.
    simpa +instances [t, w, funext_iff, ← ext_iff, (e _).surjective.forall, borelMul, permArray,
      Fin.val_inj, ite_and, Matrix.mul_apply] using h_tri
  have h_diag : ((diagramWeight (rankAt n) κ).prod fun p k ↦ t (p.1, p.2, p.2) ^ k) =
      ∏ τ, ∏ a, g τ a a ^ diagramWeight (rankAt n) κ (τ, e τ a) := by
    simp [t, ← prod_pow, Finsupp.prod_finsetProd_comm, ← and_assoc,
      ← Prod.ext_iff (y := (_, _)), ite_and, Fin.val_inj]
    -- Outside the support of the weight the exponent is zero.
    exact prod_congr rfl fun τ _ ↦ prod_congr rfl fun a _ ↦
      ite_eq_right_iff.2 fun h_zero ↦ by rw [h_zero, pow_zero]
  rw [h_sub, weylKernel_borelMul, h_diag]

end New.«GL» namespace New

/-! ### The kernel formula -/

/-! ### The form restricted from tensors -/

/-- The Gram matrix `weylGramOver` over `R`, which is the integer matrix `New.weylGram` mapped into
`R`, equals FᵀF. Here F = `fillingMatrixOver R n κ` is the integer matrix `fillingMatrix` mapped
into `R`. Thus the Gram matrix is that of the form restricted from tensors. -/
lemma weylGramOver_eq_transpose_mul :
    (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R) =
      (fillingMatrixOver R n κ)ᵀ * fillingMatrixOver R n κ := by
  rw [weylGramOver, ← fillingMatrix_transpose_mul_self]
  exact Matrix.map_mul (f := Int.castRingHom R)

/-- The Gram matrix `weylGram n κ` of the Weyl module, indexed by `WeylIndexFamily n κ` and with
entries mapped into `ℂ` (`weylGramOver`), is positive definite. It is the Gram matrix of the
restriction to the Weyl module of the form on tensors for which the standard basis tensors are
orthonormal (see `fillingMatrix_transpose_mul_self`). -/
lemma weylGramOver_posDef :
    (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ).PosDef := by
  -- The form is restricted from tensors along a real matrix `F` with a left inverse.
  let F : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℂ := fillingMatrixOver ℂ n κ
  obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := n) (κ := κ)
  have h_left : Q.map (Int.cast : ℤ → ℂ) * F = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm.trans (by simp [hQ])
  have h_inj : Injective F.mulVec := LeftInverse.injective (g := (Q.map Int.cast).mulVec) fun ξ ↦ by
    rw [mulVec_mulVec, h_left, one_mulVec]
  have h_real : Fᵀ = Fᴴ := Matrix.ext fun i T ↦ by simp [F]
  rw [weylGramOver_eq_transpose_mul, h_real]
  exact PosDef.conjTranspose_mul_self F h_inj

/-! ### Schur matrices and substitution -/

variable [IsDomain R] [CharZero R]

/-- Over a domain of characteristic zero, the map sending a coordinate vector ξ to the
polynomial ∑ (Gξ)_i b_i, G the Gram matrix, is injective. -/
lemma toPoly_injective : Function.Injective (toPoly (R := R) n κ) := by
  -- The integer `det G` is not zero, since `G` is positive definite over `ℂ`.
  have h_int : (weylGram n κ).det ≠ 0 := by
    simpa [weylGramOver, ← Int.cast_det] using (weylGramOver_posDef (n := n) (κ := κ)).det_pos.ne'
  have h_det : (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R).det ≠ 0 := by
    rwa [weylGramOver, ← Int.cast_det, Int.cast_ne_zero]
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
    eq_zero_of_mulVec_eq_zero h_det (nablaCombination_injective ?_)
  rw [nablaCombination_weylGramOver_mulVec, hξ, map_zero]

end New

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/

section SchurLemma

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.«GL» _root_.RingHom _root_.GRHReadable.Function _root_.Function

variable {Φ : Type} {K : Type _} [Field K] [CharZero K] [Fintype Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}

section Density

open _root_.Complex _root_.Function.Complex _root_.Matrix.Norms.L2Operator _root_.NormedSpace _root_.ComplexStarModule

/-- The unitary group is Zariski dense. Let P be a complex polynomial in the entries of a family
of square matrices `g τ`, and write `evalMatrix g P` for its value at `g`. If P vanishes at every
family of unitary matrices (`(g τ)ᴴ * g τ = 1` for all τ), then it vanishes at every family x. -/
lemma GL.zariski_dense_unitary (x : (τ : Φ) → Matrix (n τ) (n τ) ℂ)
    (P : MvPolynomial ((τ : Φ) × n τ × n τ) ℂ)
    (hP : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᴴ * g τ = 1) → evalMatrix g P = 0) :
    evalMatrix x P = 0 := by
  -- `P` is entire and `exp` is a submersion at `0`, so it is enough that `P` vanish at each
  -- `exp y`.
  -- The entire function `s ↦ P (exp (I • (s • -ℜ y + ℑ y)))` vanishes for real `s`, where the
  -- exponential is unitary, hence everywhere; and at `s = I` the exponent is `y`.
  refine eq_zero_of_submersion analyticOnNhd_evalMatrix hasStrictFDerivAt_exp_zero (by bound)
    (.of_forall fun y ↦ ?_) x
  let path (s : ℂ) : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ := I • (s • (-ℜ y).val + ℑ y)
  have h_entire : AnalyticOnNhd ℂ (fun s : ℂ ↦ evalMatrix (NormedSpace.exp (path s)) P) Set.univ :=
    analyticOnNhd_evalMatrix.comp (fun _ _ ↦ .comp (exp_analytic _) (f := path) (by fun_prop))
      (by simp)
  have h_real (t : ℝ) : evalMatrix (NormedSpace.exp (path t)) P = 0 := by
    -- at real `s` the exponent is skew-adjoint, so its exponential is unitary
    have h_unitary : star (NormedSpace.exp (path t)) * NormedSpace.exp (path t) = 1 :=
      Unitary.star_mul_self_of_mem (selfAdjoint.expUnitary (t • -ℜ y + ℑ y)).prop
    exact hP _ (congrFun h_unitary)
  -- The real points accumulate at `0`, so the identity theorem applies.
  have h_zero : (fun s : ℂ ↦ evalMatrix (NormedSpace.exp (path s)) P) = fun _ ↦ 0 :=
    h_entire.eq_of_frequently_eq analyticOnNhd_const
      (((hasDerivAt_id 0).ofReal_comp.tendsto_nhdsNE one_ne_zero).frequently (.of_forall h_real))
  have h_path_I : path I = y := by simp [path, smul_smul, realPart_add_I_smul_imaginaryPart]
  simpa [h_path_I] using congrFun h_zero I

end Density

variable [DecidableEq Φ]

/-- Schur's lemma for the unitary group: a complex matrix `T` that commutes with `schur κ g` for
every tuple `g` of unitary matrices is a scalar matrix.

A form of Weyl's theorem on irreducibility of the complex Schur module: the commutant of the Schur
matrices of all tuples of unitary matrices consists of scalars. -/
lemma mem_range_scalar_of_commute_schur {T : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ}
    (hT : ∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ,
      (∀ τ : Φ, (g τ)ᴴ * g τ = 1) → Commute T (schur κ g)) :
    T ∈ Set.range (scalar (WeylIndexFamily n κ)) := by
  classical
  -- The frame vector `v` spans the highest weight space, which `T` preserves, so `T v = c • v`.
  -- The translates of `v` are then eigenvectors for the same `c`, and they span the whole space.
  let v : WeylIndexFamily n κ → ℂ := weylEval n κ (permArray fun τ i ↦ (rowEquivFin n τ i : ℕ))
  -- The entries of the commutator are polynomials in `g`, and unitary tuples are Zariski dense.
  have h_comm (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
      schur κ g *ᵥ T *ᵥ v = T *ᵥ schur κ g *ᵥ v := by
    ext i
    simpa +contextual [Ring.lie_def, ↓map_mulVec, Matrix.map_sub, (hT ..).eq, comp_def,
      ← mulVec_mulVec, sub_eq_zero, sub_mulVec] using!
      zariski_dense_unitary (n := n) g ((⁅schur κ (genericMatrixAt ℂ n), T.map C⁆ *ᵥ C ∘ v) i)
  -- The diagonal tuple `D` with `2` at `(τ, a)` and `1` elsewhere scales coordinate `i` by
  -- `2 ^ tableauWeight i τ a`, and `v`, hence `T v`, by `2` to the highest weight.
  have h_weight (i : WeylIndexFamily n κ) (hi : (T *ᵥ v) i ≠ 0) (τ : Φ) (a : n τ) :
      tableauWeight i τ a = diagramWeight (rankAt n) κ (τ, rowEquivFin n τ a) := by
    let D (σ : Φ) : Matrix (n σ) (n σ) ℂ := diagonal fun b ↦ if σ = τ ∧ b ≍ a then 2 else 1
    let m : ℕ := diagramWeight (rankAt n) κ (τ, rowEquivFin n τ a)
    have hD : schur κ D *ᵥ v = (2 : ℂ) ^ m • v := toPoly_injective (by
      simp [v, D, m, rowSubst_weylKernel_permArray, ite_and, blockTriangular_diagonal])
    have h_norm : ‖(schur κ D *ᵥ T *ᵥ v) i‖ = ‖(T *ᵥ (2 : ℂ) ^ m • v) i‖ := by rw [h_comm, hD]
    simp_all [D, m, schur_diagonal, ite_and, mulVec_diagonal, mulVec_smul]
  -- As the `b_i` are independent, a linear form `φ` on polynomials has the values `(T v)_i` on
  -- them. It sees only the highest weight, so on the `b_i` it is `c` times evaluation at the frame.
  obtain ⟨L, hL⟩ : ∃ L : MatrixPoly (Σ τ : Φ, n τ) ℂ →ₗ[ℂ] WeylIndexFamily n κ → ℂ,
      L ∘ₗ nablaCombination κ = .id :=
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 nablaCombination_injective)
  let φ : MatrixPoly (Σ τ : Φ, n τ) ℂ →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ (T *ᵥ v) ∘ₗ L
  have hφ (i : WeylIndexFamily n κ) : φ (nablaBasis ℂ n κ i) = (T *ᵥ v) i := by
    simpa [φ] using congrArg (dotProduct (T *ᵥ v)) (LinearMap.congr_fun hL (Pi.single i 1))
  let c : ℂ := φ (weylKernel n κ (permArray fun τ i ↦ (rowEquivFin n τ i : ℕ)))
  have h_eigen : T *ᵥ v = c • v := by
    ext i
    rw [← hφ]
    exact map_nablaBasis_eq_map_weylKernel_mul_weylEval (rowEquivFin n) i φ fun hi τ a ↦
      (h_weight i (by rwa [← hφ]) τ a).ge
  have h_translate (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
      T *ᵥ schur κ g *ᵥ v = c • schur κ g *ᵥ v := by rw [← h_comm, h_eigen, mulVec_smul]
  refine ⟨c, toLin'.injective (ext_schur_weylEval (rowEquivFin n) fun g ↦ ?_)⟩
  simpa [v, ← mulVec_mulVec] using (h_translate fun τ ↦ (g τ).val).symm

end New

end SchurLemma
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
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

section FockForm

namespace New

open _root_.MvPolynomial _root_.GRHReadable.New.«GL» _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ : Type} {R : Type _} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ : Φ → ℕ → ℕ}
  (ξ η : WeylIndexFamily n κ → R)

/-- The Gram matrix `weylGram n κ` has as entries the integer coefficients of the generic kernel
`weylKernel` in the products b_i(x)·b_j(y), where b = `nablaBasis` are the basis minor products. It
times the matrix of Fock pairings ⟨b_i,b_j⟩ = b_i(∂)b_j(0) equals the hook number
`hookNumber κ (rankAt n)` times the identity matrix. -/
lemma weylGram_mul_fockPairing :
    (weylGram n κ * of fun i j : WeylIndexFamily n κ ↦
        fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j)) =
      hookNumber κ (rankAt n) • 1 := by
  -- Over `ℂ` let `T` be the map with `⟨ξ̂, P⟩ = (T ξ)(P)`. Both pairings make the Schur matrix of
  -- `g` adjoint to the substitution `P ↦ P(g ·)`, so `T` commutes with it and is a scalar `c`.
  let H : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ :=
    of fun i j : WeylIndexFamily n κ ↦ fockPairing ℤ (nablaBasis ℤ n κ i) (nablaBasis ℤ n κ j)
  let T : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ := (Hᵀ * weylGram n κ).map Int.cast
  have hT (ξ : WeylIndexFamily n κ → ℂ) (k : WeylIndexFamily n κ) :
      (T *ᵥ ξ) k = fockPairing ℂ (toPoly n κ ξ) (nablaBasis ℂ n κ k) :=
    (fockPairing_toPoly_nablaBasis_eq_mulVec ξ k).symm
  have h_comm (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) : T * schur κ g = schur κ g * T := by
    refine ext_iff_mulVec.2 fun ξ ↦ funext fun k ↦ ?_
    have h_expand : rowSubst g (nablaBasis ℂ n κ k) =
        ∑ j : WeylIndexFamily n κ, schur κ g k j • nablaBasis ℂ n κ j := by
      simp [← sum_schur_smul_nablaBasis FitsRanks.refl, detPow]
    calc ((T * schur κ g) *ᵥ ξ) k
      _ = fockPairing ℂ (rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (toPoly n κ ξ)) (nablaBasis ℂ n κ k) := by
        simp [← mulVec_mulVec, hT, toPoly_schur FitsRanks.refl, detPow]
      _ = fockPairing ℂ (toPoly n κ ξ) (rowSubst g (nablaBasis ℂ n κ k)) :=
        fockPairing_rowSubst _ _ _
      _ = ((schur κ g * T) *ᵥ ξ) k := by
        simp [h_expand, ← hT, ← mulVec_mulVec, mulVec.eq_1 (schur κ g), dotProduct]
  obtain ⟨c, hc⟩ : T ∈ Set.range (scalar (WeylIndexFamily n κ)) :=
    mem_range_scalar_of_commute_schur fun g _ ↦ h_comm g
  -- The frame vector `v` has the polynomial `K` with `v(K) = 1` and `⟨K, K⟩` the hook number.
  let w : (Σ τ : Φ, n τ) × ℕ → ℂ := permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ)
  let v : WeylIndexFamily n κ → ℂ := weylEval n κ w
  have h_const : (hookNumber κ (rankAt n) : ℂ) = c :=
    calc (hookNumber κ (rankAt n) : ℂ)
      _ = fockPairing ℂ (toPoly n κ v) (nablaCombination κ (weylGramOver *ᵥ v)) := by
        rw [nablaCombination_weylGramOver_mulVec, toPoly_weylEval,
          fockPairing_weylKernel_permArray_self]
      _ = (T *ᵥ v) ⬝ᵥ weylGramOver *ᵥ v := by
        simp [Fintype.linearCombination_apply, hT, dotProduct, mul_comm]
      _ = c * eval w (weylKernel n κ w) := by
        rw [← toPoly_weylEval, eval_toPoly, ← hc]
        simp [v]
      _ = c := by rw [eval_weylKernel_permArray, mul_one]
  -- This is an identity of integer matrices; transpose it, using that `G` is symmetric.
  have h_int : Hᵀ * weylGram n κ = hookNumber κ (rankAt n) • 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (hc.symm.trans ?_)
    simp [← h_const, Matrix.map_intCast, diagonal_intCast]
  simpa [weylGram_isSymm.eq] using congrArg transpose h_int

/-- Let ξ be a vector of the Weyl module `WeylIndexFamily n κ → R` over any commutative ring `R`,
and let `toPoly n κ ξ` be its polynomial Σ_i (Gξ)_i b_i. Here G is the Gram matrix `weylGramOver`
and b_i = `nablaBasis R n κ i` are the basis minor products. For each index k, the Fock pairing
⟨P,Q⟩ = P(∂)Q(0) of `toPoly n κ ξ` with b_k equals `hookNumber κ (rankAt n)` times the coordinate
ξ_k. -/
@[simp]
lemma fockPairing_toPoly_nablaBasis (k : WeylIndexFamily n κ) :
    fockPairing R (toPoly n κ ξ) (nablaBasis R n κ k) = hookNumber κ (rankAt n) * ξ k := by
  rw [fockPairing_toPoly_nablaBasis_eq_mulVec, ← weylGram_isSymm.eq, ← transpose_mul,
    weylGram_mul_fockPairing]
  simp [Matrix.map_intCast, mulVec_diagonal]

/-- For vectors ξ, η of the Weyl module over a commutative ring `R` (functions on
`WeylIndexFamily n κ`), the Fock pairing ⟨P,Q⟩ = P(∂)Q(0) of the polynomials
`toPoly n κ ξ = Σ_i (Gξ)_i b_i` and `toPoly n κ η` equals the hook number times ξᵀ G η. Here the b_i
are the basis products of minors `nablaBasis`, indexed by `WeylIndexFamily n κ`. G is the integer
Gram matrix `weylGram`, the coefficients of the generic kernel `weylKernel` in the products b_i(x)
b_j(y), mapped into `R`. The hook number is ⟨f,f⟩, where f is the product over places τ of the
leading principal h×h minors raised to κ_τ(h), for h < |n_τ|. -/
@[simp]
lemma fockPairing_toPoly_toPoly :
    fockPairing R (toPoly n κ ξ) (toPoly n κ η) =
      hookNumber κ (rankAt n) * ξ ⬝ᵥ weylGramOver *ᵥ η := by
  simp [← nablaCombination_weylGramOver_mulVec η, mul_rotate', linearCombination_apply, dotProduct,
    mul_sum]

end New

end FockForm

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

/-- For a complex coordinate vector ξ, the real part of ξ* G ξ, where G is the integer Gram
matrix. It is the squared norm of ξ for the Hermitian form of G, which is positive definite. -/
noncomputable def weylNormSq : ℝ :=
  re (star ξ ⬝ᵥ (weylGram n κ).map (Int.cast : ℤ → ℂ) *ᵥ ξ)

@[simp]
lemma weylNormSq_nonneg : 0 ≤ weylNormSq ξ := weylGramOver_posDef.posSemidef.re_dotProduct_nonneg ξ

lemma weylNormSq_smul (t : ℂ) : weylNormSq (t • ξ) = ‖t‖ ^ 2 * weylNormSq ξ := by
  simp [weylNormSq, mulVec_smul, ← mul_assoc, mul_conj', sq]

/-- The squared Gram norm of `σ ∘ (t • ξ)` is `‖σ t‖ ^ 2` times that of `σ ∘ ξ`, for multiplicative
`σ`. -/
@[simp]
lemma weylNormSq_comp_smul {F : Type*} [FunLike F ℂ ℂ] [MulHomClass F ℂ ℂ] (σ : F) (t : ℂ) :
    weylNormSq (σ ∘ (t • ξ)) = ‖σ t‖ ^ 2 * weylNormSq (σ ∘ ξ) := by
  have h_comp : σ ∘ (t • ξ) = σ t • (σ ∘ ξ) := funext fun i ↦ map_mul σ t (ξ i)
  rw [h_comp, weylNormSq_smul]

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
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable (E) in
/-- Weights. For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of columns
of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant. -/
abbrev Weight : Type := (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)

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
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

section GroupRingOperators

open _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.QuotientGroup _root_.Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

/-- The linear map `k[G] → k[G / K]` sending `∑ a_g [g]` to `∑ a_g [gK]`. It is written as the
action of the group ring element on the basis vector of the trivial coset. -/
@[local simp]
def cosetFn (a : k[G]) : G ⧸ K →₀ k :=
  ((ofMulAction k G (G ⧸ K)).asAlgebraHom a (MonoidAlgebra.single ⟦1⟧ 1)).coeff

end New.Variety

end GroupRingOperators

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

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
-- module Solutions.GRHReadable.Lib.Weil.Construction.ProductsAndTransport
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

omit [CMType E] [Fintype n] [DecidableEq n] [Fintype n₂] [DecidableEq n₂] [Fintype n₁]
  [DecidableEq n₁] [WeilData E] in
/-- The splitting of the coordinates induces a sign-compatible splitting of the real coordinates,
which are indexed by pairs (infinite place, coordinate). -/
lemma realSigns_comp_split :
    realSigns E s ∘
        (Equiv.prodSumDistrib (InfinitePlace E) n₁ n₂).symm.trans
          (Equiv.prodCongr (Equiv.refl (InfinitePlace E)) e) =
      realSigns E s₁ ⊕ᵥ realSigns E s₂ := by simp_all [funext_iff]

namespace Space

/-- Let the coordinates of V split along e : n₁ ⊕ n₂ ≃ n into those of V₁ and V₂, with compatible
signs (`hs`), and let f₁ ⊠ f₂ be the box product 𝒮(V₁) × 𝒮(V₂) → 𝒮(V). For an adelic vector x, the
Heisenberg operator satisfies ϱ(x)(f₁ ⊠ f₂) = ϱ(x₁)f₁ ⊠ ϱ(x₂)f₂, where x₁ = x ∘ e ∘ inl and x₂ = x ∘
e ∘ inr are the two parts of x. -/
lemma rho_boxProd (x : n → 𝔸 E) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.ϱ x (boxProd hs f₁ f₂) = boxProd hs (V₁.ϱ (x ∘ e ∘ inl) f₁) (V₂.ϱ (x ∘ e ∘ inr) f₂) :=
  heisenbergOp_tmul _ f₁ f₂ x

/-- When the coordinates and signs of V split into those of V₁ and V₂, ϱ(y₁)f₁ ⊠ ϱ(y₂)f₂ = ϱ(y)(f₁ ⊠
f₂), where y is the vector with parts y₁ and y₂. -/
lemma boxProd_rho (y₁ : n₁ → 𝔸 E) (y₂ : n₂ → 𝔸 E) (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    boxProd hs (V₁.ϱ y₁ f₁) (V₂.ϱ y₂ f₂) = V.ϱ ((y₁ ⊕ᵥ y₂) ∘ e.symm) (boxProd hs f₁ f₂) := by
  simp [rho_boxProd, comp_def]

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
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.RealTheta
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.Matrix.IsAccretive.conjTranspose_mul_mul _root_.GRHReadable.Matrix.IsAccretive.weightMinors_ne_zero _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real data, the entire theta function, and the real vacuum in the mixed model

A datum f in `New.𝒮` V is a function on adelic vectors, f(x) = θ(ϱ(x)f), where θ is the theta
functional and ϱ the Heisenberg operators. For v in Fock space we write v ⊗ f = ∫ v(y) ϱ(y) f dy
over real vectors y, and compute its inner products and theta value. If all signs are +1 and f is
fixed by the real vacuum projection, then the theta function Θ_f(y) = f(y) exp(|y|²/2) is entire.
The last part computes the real vacuum and the map `T 0` in a mixed Schrödinger model `T`.

## Main definitions and results

* `New.Space.eq_zero_of_apply_realVec_eq_zero`: f is determined by its values on real vectors, by
  strong approximation and quasi-periodicity under rational vectors.
* `New.Space.entireTheta`: the function Θ_f(y) = f(y) exp(|y|²/2).
* `New.Space.entireTheta_eq_integral`, `New.Space.differentiable_entireTheta`: if all signs are +1
  and inserting the Gaussian as real vector (`New.Space.projReal`) fixes f, then Θ_f is an integral
  against the kernel exp(∑ y_p conj w_p), hence entire.
* `New.Space.theta_integrated_polyVector_eq_integral_entireTheta`: if all signs are +1, the theta
  value of v_P ⊗ f for a polynomial vector v_P is ∫ P(conj y) Θ_f(y) exp(−|y|²) dy.
* `New.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw`: in a mixed Schrödinger model `T`,
  the value `T x (ω(g) P f)` is a Gaussian in the real point `x`, for `P` the real vacuum projection
  and `g` adapted to the splitting.
* `New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq`: `T 0 ∘ ω(g)` acts on the
  real part by a bounded map of Fock spaces. Here `V.integrated v f`, written v ⊗ f, gives `f` the
  real part `v`, and `V.projReal` is the case of the real vacuum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.realVec`: the additive map from ℂ^{places × n} to 𝔸^n that multiplies the coordinates at τ by
  (2π Im τȷ)^(−1/2) and puts zero at the finite places.
* `New.Fock.realVac`: the function on ℂ^ι sending x to exp(−|x|²/2).
* `New.Space.Splitting.IsMixedLaw`: the law of a mixed Schrödinger model `T x : 𝒮 V → 𝒮 V₀`,
  `x ∈ 𝔸ᵖ`: for `y = l a + ι w + k b`, `T x (ϱ y f)` is `β (2 x + a) b` times `ϱ w (T (x + a) f)`.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New.Space

/-! ## Inner products and theta values of real data -/

section RealData

open _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep

variable {E n : Type*}
  {s : n → ℤˣ} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (V : Space E n s) (v w : IsVacuum.Model (realHeisenberg (realSigns E s))) (f f' : 𝒮 V)

/-- For v in the Fock space, f in 𝒮(V) and a bounded linear map T from 𝒮(V) to a Banach space,
T(v ⊗ f) = ∫ v(y) T(ϱ(y) f) dy, with y over real vectors in Fock coordinates (`New.realVec`). -/
lemma map_integrated_eq_integral_realVec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (T : 𝒮 V →L[ℂ] Y) :
    T (V.integrated v f) = ∫ y : NumberField.InfinitePlace E × n → ℂ,
      v y • T (V.ϱ (realVec y) f) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  simp [integrated, map_integrated_eq_integral]

/-- For `v` in the Fock space and `f` in 𝒮(V), `θ(v ⊗ f) = ∫ v(y) f(realVec y) dy`, where
`v ⊗ f = ∫ v(y) ϱ(y)f dy` is `New.Space.integrated` and `f(x) = θ(ϱ(x)f)`. Here `y` runs over
complex vectors indexed by (infinite place, coordinate) with the measure
`New.Fock.normalizedVolume`, and `realVec` turns `y` into an adelic vector by scaling the
coordinates at `τ` by `(2π Im τ(ȷ))^(−1/2)`, with zero at the finite places. -/
lemma theta_integrated :
    V.θ (V.integrated v f) = ∫ y : NumberField.InfinitePlace E × n → ℂ,
      v y * f (realVec y) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  simp [map_integrated_eq_integral_realVec]

end RealData

/-!
## The theta function on real vectors

A datum f in `New.𝒮` V is applied to an adelic vector x as f(x) = θ(ϱ(x)f), θ the theta functional
of V. Here this function is restricted to real vectors, `New.realVec` y, with y in complex Fock
coordinates and finite part zero.
-/

section EntireTheta

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Fock _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.Prod

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} (f : 𝒮 V)

omit [Fintype n] [DecidableEq n] in
@[fun_prop]
lemma continuous_realVec :
    Continuous (realVec : (NumberField.InfinitePlace E × n → ℂ) → n → 𝔸 E) := by continuity

/-- For f in 𝒮(V), the function Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2) of a real vector y in Fock
coordinates, placed in the adelic vectors with finite part zero. -/
noncomputable def entireTheta (y : NumberField.InfinitePlace E × n → ℂ) : ℂ :=
  f (realVec y) / realVac y

variable {f}

/-- If all signs are +1 and inserting the Gaussian as real vector fixes f, then
Θ_f(y) = ∫ exp(∑_p y_p conj w_p) exp(−|w|²/2) f(w) dw, over real vectors w with Lebesgue
measure divided by π to the number of coordinates. -/
lemma entireTheta_eq_integral (hs : s = 1) (h_projReal : V.projReal f = f)
    (y : NumberField.InfinitePlace E × n → ℂ) :
    entireTheta f y = ∫ w : NumberField.InfinitePlace E × n → ℂ,
      Complex.exp (∑ p : NumberField.InfinitePlace E × n, y p * conj (w p)) *
        (realVac w * f (realVec w)) ∂normalizedVolume (NumberField.InfinitePlace E × n) := by
  -- As `f` is `V.integrated vacVector f`, its value at `realVec y` is an integral against the
  -- translated vacuum.
  have h_value : f (realVec y) = ∫ w, realHeisenbergOp y (Fock.vacVector (ε := realSigns E s)) w *
      f (realVec w) ∂normalizedVolume _ := by
    rw [← theta_integrated, integrated_realHeisenbergOp, h_projReal, theta_rho]
  -- By `beta_mul_realVac` the translated vacuum at `w` is `realVac w * realVac y` times the
  -- exponential.
  have h_translate (w : NumberField.InfinitePlace E × n → ℂ) :
      realHeisenbergOp y (Fock.vacVector (ε := realSigns E s)) w =
        realVac w * realVac y * exp (∑ p, y p * conj (w p)) := by
    simp [hs, beta_mul_realVac, holomorphicCoord_eq, dotProduct]
  have h_ne : realVac y ≠ 0 := exp_ne_zero _
  simp_rw [entireTheta, h_value, h_translate, ← integral_div]
  congr with w
  field_simp

/-- Suppose all signs `s` are +1 and `f` is fixed by the real vacuum projection
`f ↦ ∫ exp(−|y|²/2) ϱ(y)f dy` (`projReal`). Then `Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2)` is complex
differentiable everywhere as a function of the complex vector `y`, indexed by (infinite place,
coordinate), that gives a real vector in Fock coordinates. -/
@[fun_prop]
lemma differentiable_entireTheta (hs : s = 1) (h_projReal : V.projReal f = f) :
    Differentiable ℂ (entireTheta f) := by
  -- Differentiate the integral formula `entireTheta_eq_integral` under the integral sign.
  rw [funext (entireTheta_eq_integral hs h_projReal)]
  intro y
  -- For `‖z‖ < ‖y‖ + 1` the integrand is dominated by one integrable function of `w`.
  let C : ℝ := ∑ _p : NumberField.InfinitePlace E × n, (‖y‖ + 1)
  have h_dominated : ∀ᶠ z in nhds y, ∀ w : NumberField.InfinitePlace E × n → ℂ,
      DifferentiableAt ℂ (fun z' ↦ (∑ p, z' p * conj (w p)).exp * (realVac w * f (realVec w))) z ∧
        ‖(∑ p, z p * conj (w p)).exp * (realVac w * f (realVec w))‖ ≤
          (C * ‖w‖).exp * ‖realVac w‖ * (‖V.θ‖ * ‖f‖) := by
    filter_upwards [tendsto_norm.eventually_lt_const (lt_add_one ‖y‖)] with z hz w
    refine ⟨by fun_prop, ?_⟩
    have h_exponent : ‖∑ p, z p * conj (w p)‖ ≤ C * ‖w‖ := by
      refine (norm_sum_le_of_le _ fun p _ ↦ ?_).trans_eq (sum_mul univ (fun _ ↦ ‖y‖ + 1) ‖w‖).symm
      grw [norm_mul, norm_conj, norm_le_pi_norm z, hz, norm_le_pi_norm w]
    rw [norm_mul, norm_mul, ← mul_assoc]
    grw [norm_exp_le_exp_norm, h_exponent, norm_apply_le]
  exact (eventually_differentiableAt_integral ((integrable_exp_mul_realVac C).mul_const _)
    (fun z ↦ by fun_prop [realVac]) h_dominated).self_of_nhds

end EntireTheta

end New.Space

/-!
## The real vacuum in a mixed Schrödinger model

A splitting `D` (`New.Space.Splitting`) writes `V` as `l Eᵖ ⊕ ι V₀ ⊕ k Eᵖ` with `l`, `k` isotropic
and dual. Only the infinite places are treated. The last three results concern an element `g` of
`G E s` adapted to some `t` in `GL_p(𝔸)` (`New.Space.Splitting.IsAdapted`): the matrix
`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at the infinite places and integral finite entries.
-/

namespace New.Space.Splitting

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Exchange _root_.Prod _root_.Complex _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type _} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
  (L : 𝒮 V →L[ℂ] 𝒮 V₀) (A : Matrix n p (𝔸 E)) {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}

/-- The archimedean part of an adelic matrix A as one complex matrix, block diagonal over the
infinite places, whose block at τ is the τ-component of A. -/
noncomputable def realMatrix {E : Type _} [Field E] [NumberField E] (A : Matrix n p (𝔸 E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × p) ℂ :=
  (blockDiagonal (A.map <| evalInf ·)).submatrix Prod.swap Prod.swap

/-- In the coordinates of the orthogonal sum of `s` and `s₀` (`New.Fock.realCoordSum`, whose `equiv`
joins a pair into one function on places × (n ⊕ n₀); `⊕ᵥ` joins two vectors likewise), `realVec` of
a pair is the pair of the `realVec`s. -/
lemma realVec_realCoordSum (x : (InfinitePlace E × n → ℂ) × (InfinitePlace E × n₀ → ℂ)) :
    realVec
        ((realCoordSum (realSigns_comp_split (E := E) (signs_comp_refl (t := s ⊕ᵥ s₀)))).equiv x) =
      realVec x.fst ⊕ᵥ realVec x.snd := by
  simp only [realCoordSum]
  funext i
  rcases i with i | i <;> rfl

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
/-- Acting by `realMatrix A` in Fock's coordinates is acting by `A` on real adelic vectors. -/
lemma realVec_realMatrix_mulVec (y : InfinitePlace E × p → ℂ) :
    realVec (realMatrix A *ᵥ y) = A *ᵥ realVec y := by
  ext i
  · simp [realVec, realMatrix, mulVec_eq_sum, mul_assoc, fst_sum, blockDiagonal, sum_prod_type]
  · simp [realVec, realMatrix, mulVec_eq_sum, snd_sum, blockDiagonal, sum_prod_type]

omit [WeilData E] [DecidableEq n] [Fintype p] in
/-- If `A` has orthonormal columns at the infinite places (and integral finite entries), then
`realMatrix A` has orthonormal columns. -/
lemma conjTranspose_realMatrix_mul_self (hA : IsOrthoIntegral A) :
    (realMatrix A)ᴴ * realMatrix A = 1 := by
  -- `realMatrix A` reorders a block diagonal matrix; by `h_orth` each block, the component of
  -- `A` at an infinite place, has orthonormal columns.
  obtain ⟨h_orth, -⟩ := hA
  rw [realMatrix, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Prod.swap_bijective,
    blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp [h_orth, ← Pi.one_def, submatrix_one _ Prod.swap_injective]

/-- For a splitting of V over V₀, write y = la + ιw + kb and y' = la' + ιw' + kb'. Then
β(y,y') = ψ(½ȷ(a'*b + b'*a)) β₀(w,w'), with β₀ the bicharacter for the signs of V₀. -/
lemma beta_eq_coords (y y' : n → 𝔸 E) :
    (adelicHeisenberg E s).β y y' =
      (adelicHeisenberg E 1).β (D.kCoord *ᵥ y) (D.lCoord *ᵥ y') *
        (adelicHeisenberg E 1).β (D.lCoord *ᵥ y) (D.kCoord *ᵥ y') *
        (adelicHeisenberg E s₀).β (D.iCoord *ᵥ y) (D.iCoord *ᵥ y') := by
  -- Split `y` along `k`, `ι`, `l` and pair each part with `y'`.
  rw [← one_mulVec y, ← D.sum_frame_mul_coord_eq_one]
  simp [star_mulVec_dotProduct, conjTranspose_coord, field, Matrix.mul_assoc, mul_add,
    adelicHeisenberg, add_mulVec, mulVec_add, AddChar.map_add_eq_mul]

/-- If a bounded map `L : 𝒮 V → 𝒮 V₀` is (a) invariant under the Heisenberg operators along `k`
and (b) intertwines those of `V₀`, then the family `x ↦ L ϱ(l x)` obeys the law of a mixed
model. -/
lemma isMixedLaw_comp_rho
    (hk : ∀ (b : p → 𝔸 E) (f : 𝒮 V), L (V.ϱ (D.kAdelic *ᵥ b) f) = L f)
    (hi : ∀ (w : n₀ → 𝔸 E) (f : 𝒮 V), L (V.ϱ (D.iAdelic *ᵥ w) f) = V₀.ϱ w (L f)) :
    D.IsMixedLaw fun x : p → 𝔸 E ↦ L ∘L V.ϱ (D.lAdelic *ᵥ x) := by
  intro x y f
  -- Split y = k b + ι w + l a. By `hk` the left side may be preceded by ϱ(-k b), and by `hi` the
  -- operator ϱ(w) on the right moves inside L as ϱ(ι w).
  have h_split : y = (D.kAdelic * D.kCoord + D.iAdelic * D.iCoord + D.lAdelic * D.lCoord) *ᵥ y := by
    rw [D.sum_frame_mul_coord_eq_one, one_mulVec]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hk (D.kCoord *ᵥ -y), ← hi, h_split]
  -- Both sides are now multiples of L ϱ(l x + ι w + l a) f, and by `beta_eq_coords` the scalars
  -- agree.
  have h_vec :
      -((D.kAdelic * D.kCoord) *ᵥ y) + (D.lAdelic *ᵥ x + ((D.kAdelic * D.kCoord) *ᵥ y +
          (D.iAdelic * D.iCoord) *ᵥ y + (D.lAdelic * D.lCoord) *ᵥ y)) =
        (D.iAdelic * D.iCoord) *ᵥ y + (D.lAdelic *ᵥ x + (D.lAdelic * D.lCoord) *ᵥ y) := by
    abel
  simp [D.beta_eq_coords, mulVec_neg, add_left, smul_smul, add_mulVec, mulVec_add, mul, h_vec]

/-- The Gaussian integral along the isotropic frame `k`. With e(y) = exp(−|y|²/2) and β the
bicharacter of `realHeisenberg 1` on ℂ^ι, the integral of β(2x + c, b) e(c) e(b) over b is
exp(−|x|²) e(x + c)² 2^|ι|. -/
lemma integral_beta_mul_realVac {ι : Type*} [Fintype ι] [DecidableEq ι] (x c : ι → ℂ) :
    ∫ b : ι → ℂ, (realHeisenberg 1).β (x + (x + c)) b * (realVac c * realVac b) ∂normalizedVolume ι
      = exp (-(star x ⬝ᵥ x)) * (realVac (x + c) ^ 2 * 2 ^ Fintype.card ι) := by
  set y : ι → ℂ := x + (x + c) with hy
  -- The integral of exp(-(b + y)*(b - y) / 2) over b, by a shift in `integral_gauss`.
  have h_gauss :
      ∫ b : ι → ℂ, exp (-(2⁻¹ * (star b ⬝ᵥ b + star y ⬝ᵥ b - (star b ⬝ᵥ y + star y ⬝ᵥ y))))
        ∂normalizedVolume ι = 2 ^ Fintype.card ι := by
    simpa using (integral_add_right_eq_self _ y).trans
      (integral_gauss (A := scalar ι 2⁻¹) (by simp [IsAccretive, add_pos]) (y + y))
  have h_square (b : ι → ℂ) :
      (realHeisenberg 1).β y b * (realVac c * realVac b) = realVac c * realVac y *
        exp (-(2⁻¹ * (star b ⬝ᵥ b + star y ⬝ᵥ b - (star b ⬝ᵥ y + star y ⬝ᵥ y)))) := by
    have h_β : (realHeisenberg 1).β y b = exp ((star b ⬝ᵥ y - star y ⬝ᵥ b) / 2) := by
      simp [realHeisenberg, signMatrix]
    simp only [h_β, realVac, ← exp_add]
    congr 1
    ring
  -- The parallelogram identity |c|² + |2x + c|² = 2|x|² + 2|x + c|².
  have h_parallelogram : realVac c * realVac y = exp (-(star x ⬝ᵥ x)) * realVac (x + c) ^ 2 := by
    simp only [hy, realVac, sq, ← exp_add, star_add, add_dotProduct, dotProduct_add]
    congr 1
    ring
  simp_rw [h_square, integral_const_mul, h_gauss, h_parallelogram, mul_assoc]

/-- The real vacuum is a Gaussian in the mixed model. Let `T` obey the law of a mixed model
(`IsMixedLaw`) for the splitting `D`, and let `g` be adapted to `t` (`IsAdapted`). With `P`, `P₀`
the real vacuum projections of `V`, `V₀`, we have
`T x (ω(g) P f) = exp(−|a|²) P₀ (T 0 (ω(g) P f))` at the point `x = (t⁻¹)ᴴ (realVec a)`. -/
lemma IsAdapted.omega_projReal_of_isMixedLaw (hT : D.IsMixedLaw T) {g : G E s}
    {t : GL p (𝔸 E)} (hg : D.IsAdapted g t) (a : InfinitePlace E × p → ℂ) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ realVec a) (V.ω g (V.projReal f)) =
      exp (-(Star.star a ⬝ᵥ a)) • V₀.projReal (T 0 (V.ω g (V.projReal f))) := by
  -- Write P f = ∫ e(y) ϱ(y) f dy, e the Gaussian, in the coordinates y = (c, b, w) of the adapted
  -- frame. Under T the b-integral is a Gaussian integral and the w-integral is P₀. This gives
  -- T((t⁻¹)ᴴ realVec x) ω(g) P f = exp(-|x|²) C with C independent of x; compare with x = 0.
  have h_orth : (realMatrix (D.frameAt g t))ᴴ * realMatrix (D.frameAt g t) = 1 :=
    conjTranspose_realMatrix_mul_self _ hg
  have h_orth' : realMatrix (D.frameAt g t) * (realMatrix (D.frameAt g t))ᴴ = 1 := by
    simp +arith [D.card_eq, h_orth, mul_eq_one_comm_of_card_eq]
  -- The frame is a unitary matrix, so it keeps the Gaussian and hence (`measurePreserving_equiv`)
  -- the measure.
  have h_vac (y : InfinitePlace E × ((p ⊕ p) ⊕ n₀) → ℂ) :
      realVac (realMatrix (D.frameAt g t) *ᵥ y) = realVac y := by
    simp [realVac, star_mulVec_dotProduct, h_orth]
  have h_frame : MeasurePreserving (realMatrix (D.frameAt g t) *ᵥ ·) (normalizedVolume _)
      (normalizedVolume _) :=
    measurePreserving_equiv (realHeisenberg 1) (realHeisenberg 1)
      (φ := {toLin'OfInv h_orth h_orth' with}) h_vac
  -- Splitting the coordinates as ((c, b), w), and then as (c, b), preserves the measure too.
  let outer : (realHeisenberg (realSigns E ((1 : p ⊕ p → ℤˣ) ⊕ᵥ s₀))).OrthogonalSum
      (realHeisenberg (realSigns E (1 : p ⊕ p → ℤˣ))) (realHeisenberg (realSigns E s₀)) realVac :=
    realCoordSum (realSigns_comp_split signs_comp_refl)
  let inner : (realHeisenberg (realSigns E ((1 : p → ℤˣ) ⊕ᵥ (1 : p → ℤˣ)))).OrthogonalSum
      (realHeisenberg (realSigns E (1 : p → ℤˣ))) (realHeisenberg (realSigns E (1 : p → ℤˣ)))
        realVac :=
    realCoordSum (realSigns_comp_split signs_comp_refl)
  let coord (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      InfinitePlace E × n → ℂ :=
    realMatrix (D.frameAt g t) *ᵥ outer.equiv (inner.equiv (c, b), w)
  have h_fubini (F : (InfinitePlace E × n → ℂ) → 𝒮 V₀) (hF : Integrable F (normalizedVolume _)) :
      ∫ y, F y ∂normalizedVolume _ =
        ∫ c, ∫ b, ∫ w, F (coord c b w) ∂normalizedVolume _ ∂normalizedVolume _ ∂normalizedVolume
          _ := by
    obtain ⟨h_int, h_outer⟩ := (h_frame.comp outer.measurePreserving_equiv).fubini hF
    exact h_outer.symm.trans
      (inner.measurePreserving_equiv.integral_integral_comp h_int.integral_prod_left).symm
  -- The character of the law at real vectors is the real bicharacter.
  have h_char (y b : InfinitePlace E × p → ℂ) :
      (adelicHeisenberg E 1).β (realVec y) (realVec b) = (realHeisenberg 1).β y b := by
    simpa [realHeisenberg, signMatrix, adelicHeisenberg] using
      (adelicSum E (n := p) 1).beta_equiv (y, 0) (b, 0)
  let N (x : InfinitePlace E × p → ℂ) : 𝒮 V →L[ℂ] 𝒮 V₀ := T (t.val⁻¹ᴴ *ᵥ realVec x) ∘L V.ω g
  -- The law of T in the coordinates (c, b, w).
  have h_law (x c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      N x (V.ϱ (realVec (coord c b w)) f) =
        (realHeisenberg 1).β (x + (x + c)) b • V₀.ϱ (realVec w) (N (x + c) f) := by
    rw [← h_char]
    simp [hT, N, coord, outer, inner, realVec_realMatrix_mulVec, frameAt, ← g.adeleMatrix.mul_assoc,
      adelicHeisenberg, ← G.adeleMatrix_mul, star_mulVec_dotProduct, ← conjTranspose_mul, mul_add,
      realVec_realCoordSum, omega_rho, mulVec_add, AddChar.map_add_eq_mul]
  have h_vac_coord (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      realVac (coord c b w) = realVac c * realVac b * realVac w := by
    simp only [coord, h_vac, OrthogonalSum.vac_equiv]
  -- The main formula, after any bounded operator M.
  have key (x : InfinitePlace E × p → ℂ) (M : 𝒮 V₀ →L[ℂ] 𝒮 V₀) :
      M (N x (V.projReal f)) = exp (-(star x ⬝ᵥ x)) •
        ∫ c, (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
          M (V₀.projReal (N c f)) ∂normalizedVolume _ := by
    have h_int : Integrable (fun y ↦ realVac y • M (N x (V.ϱ (realVec y) f)))
        (normalizedVolume _) :=
      (Fock.vacVector (ε := realSigns E s)).integrable.smul_bdd (‖M ∘L N x‖ * ‖f‖) (by fun_prop)
        (.of_forall fun y ↦ by simpa [Rep.norm_map] using (M ∘L N x).le_opNorm (V.ϱ (realVec y) f))
    -- The w-integral is the projection on the real vacuum of `V₀`.
    have h_proj (u : 𝒮 V₀) :
        ∫ w, realVac w • M (V₀.ϱ (realVec w) u) ∂normalizedVolume _ = M (V₀.projReal u) :=
      (V₀.map_integrated_eq_integral_realVec Fock.vacVector u M).symm
    calc M (N x (V.projReal f))
        = ∫ y, realVac y • M (N x (V.ϱ (realVec y) f)) ∂normalizedVolume _ :=
          V.map_integrated_eq_integral_realVec Fock.vacVector f (M ∘L N x)
      _ = ∫ c, ∫ b, ∫ w, ((realHeisenberg 1).β (x + (x + c)) b * (realVac c * realVac b)) •
            realVac w • M (V₀.ϱ (realVec w) (N (x + c) f))
            ∂normalizedVolume _ ∂normalizedVolume _ ∂normalizedVolume _ := by
          simp only [h_fubini _ h_int, h_law, h_vac_coord, map_smul, smul_smul, mul_comm, mul_assoc]
      _ = ∫ c, exp (-(star x ⬝ᵥ x)) •
            (realVac (x + c) ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
              M (V₀.projReal (N (x + c) f)) ∂normalizedVolume _ := by
          simp only [integral_smul, h_proj, integral_smul_const, integral_beta_mul_realVac,
            mul_smul (exp _)]
      _ = _ := by
          rw [integral_smul]
          exact congrArg _ (integral_add_left_eq_self (fun c ↦
            (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) • M (V₀.projReal (N c f))) x)
  -- At x = 0 the formula with M = P₀ identifies the integral with P₀ T₀ ω(g) P f.
  have h_zero : V₀.projReal (T 0 (V.ω g (V.projReal f))) =
      ∫ c, (realVac c ^ 2 * 2 ^ Fintype.card (InfinitePlace E × p)) •
        V₀.projReal (N c f) ∂normalizedVolume _ := by
    simpa [realVac, N] using key 0 V₀.projReal
  rw [h_zero]
  exact key a 1

end New.Space.Splitting
end GRHReadable
end


