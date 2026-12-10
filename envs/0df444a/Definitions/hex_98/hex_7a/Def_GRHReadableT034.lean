-- Prove2me | Definitions.hex_98.hex_7a.Def_GRHReadableT034
-- name    : GRHReadableT034
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:13:20.888332+00:00
-- url     : https://prove2.me/theorems/987ac052-9a5a-5490-aea6-855a437a8354
-- title:
--   Definitions bundle GRHReadableT034 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 144 declarations of that development: 49 definitions, 7 inductive types or structures, 8 instances and 80 theorems. The definitions and types are `GRHReadable.New.BesselSystem`, `GRHReadable.New.Floors.Place.heisenbergMeasure`, `GRHReadable.New.Floors.TraceOne.heisenbergElem`, `GRHReadable.New.Fock.MixedModel`, `GRHReadable.New.FullOrCut`, `GRHReadable.New.HasLocalBounds`, `GRHReadable.New.InCut`, `GRHReadable.New.IsBesselFunction`, `GRHReadable.New.IsCutPair`, `GRHReadable.New.IsDecayMajorant`, `GRHReadable.New.PEL.levelTorsion`, `GRHReadable.New.RealPlace.HasSchurBound`, `GRHReadable.New.RealPlace.IsFreeEntry`, `GRHReadable.New.RealPlace.IsFreeEntry₀`, `GRHReadable.New.RealPlace.UpperEntries`, `GRHReadable.New.RealPlace.embedH`, `GRHReadable.New.RealPlace.freeEntries`, `GRHReadable.New.RealPlace.liftUnitriangular`, `GRHReadable.New.RealPlace.unipotentOf`, `GRHReadable.New.RealPlace.unitriangularMatrix`, `GRHReadable.New.SchurLe`, `GRHReadable.New.Shape.FrameMatrix`, `GRHReadable.New.Shape.G₁`, `GRHReadable.New.Shape.J₁`, `GRHReadable.New.Shape.UnipotentParams`, `GRHReadable.New.Shape.besselHaar`, `GRHReadable.New.Shape.besselHaar₀`, `GRHReadable.New.Shape.definiteCols`, `GRHReadable.New.Shape.dualCols`, `GRHReadable.New.Shape.isotropicCols`, `GRHReadable.New.Shape.openCellConst`, `GRHReadable.New.Shape.scaledVolumeRatio`, `GRHReadable.New.Shape.zCol`, `GRHReadable.New.ThetaTori.PeriodMap.bicharacter`, `GRHReadable.New.ThetaTori.PeriodMap.lagrangianTheta`, `GRHReadable.New.ThetaTori.PeriodMap.thetaCoord`, `GRHReadable.New.Variety.ReducedClosure`, `GRHReadable.New.Variety.ReducedClosure.proj`, `GRHReadable.New.ZetaIntegral.adelicBox`, `GRHReadable.New.ZetaIntegral.principalIdelesToRange` and 16 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.LocalFactors`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.ClassField.HeckeL.IdelicThetaSum`, `Lib.DiscreteSeries.Bessel.Basic`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.General.Geometry.GaloisCovers`, `Lib.General.LinearAlgebra.PartnerAlgebra`, `Lib.Shimura.GoodReduction.MultiplicativeNorm`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Weil.Construction.FiniteMultiplier`, `Lib.Weil.MixedModel.FockSections`, `Lib.Weil.TameGaussSum`, `New.Spanning.Bessel.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024` and `GRHReadableT025` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050`, `GRHReadableT051`, `GRHReadableT052`, `GRHReadableT053`, `GRHReadableT058` and `GRHReadableT059`; the proofs of `GRHReadable.New.labelChar_X_sub_C`, `GRHReadable.New.rankInner_labelChar`, `GRHReadable.New.rankInner_labelChar_mul_constOne`, `GRHReadable.New.rankPart_labelChar` and `GRHReadable.New.skew_greenTau_labelChar_eq_zero`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

namespace New

open _root_.GRHReadable.Set _root_.Set _root_.QuotientAddGroup _root_.Rat _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.IsDualFamily

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [PlaceEmbedding E]

/-- Strong approximation for a totally complex field `E`. Let `S` be a nonempty set of finite
places. The sums `toAdele r + Exchange.idemAdele S * u`, with `r : E` and `u` an adele, are dense
in the adeles. These are the sums of an element of `E` and an adele that vanishes at infinity and
at the finite places outside `S`. -/
lemma strong_approximation {S : Set (FinPlace E)} (hS : S.Nonempty) :
    DenseRange fun p : E × 𝔸 E ↦ toAdele p.1 + Exchange.idemAdele S * p.2 := by
  -- The sums are the range of the additive map `σ`; let `B` be the closure of this subgroup. If
  -- `x ∉ B`, a continuous `f` on the quotient by `B` separates `x` from `0`. Subtract its mean:
  -- Fourier theory on the adeles modulo `E` shows that the result vanishes.
  let σ : E × 𝔸 E →+ 𝔸 E :=
    (toAdele (E := E)).toAddMonoidHom.coprod (AddMonoidHom.mulLeft (Exchange.idemAdele S))
  let B : AddSubgroup (𝔸 E) := σ.range.topologicalClosure
  have hB_closed : IsClosed (B : Set (𝔸 E)) := AddSubgroup.isClosed_topologicalClosure σ.range
  refine fun x ↦ by_contra fun hx : x ∉ B ↦ ?_
  obtain ⟨f, hf_cont, hf_ne⟩ : ∃ f : 𝔸 E ⧸ B → ℝ, Continuous f ∧ f x ≠ f 0 :=
    separatesPoints_continuous_of_t35Space (mt (eq_zero_iff x).1 hx)
  have h_per (r : E) (u y : 𝔸 E) : f (y + (toAdele r + Exchange.idemAdele S * u) : 𝔸 E) = f y :=
    congrArg f (mk_add_of_mem y (subset_closure ⟨(r, u), rfl⟩))
  let mean : ℂ := ⨍ q : 𝔸 E ⧸ ratAdeles E, (f q.out : ℂ) ∂.addHaarMeasure ⊤
  have h_isPer : IsContPeriodic (ratAdeles E) fun y : 𝔸 E ↦ f y - mean :=
    ⟨by fun_prop, by simpa [ratAdeles, add_comm] using fun r : E ↦ h_per r 0⟩
  have h_const : ∀ y : 𝔸 E, f y - mean = 0 := by
    -- It is enough that the Fourier coefficient vanishes at every `r` whose character is compatible
    -- with the translation symmetries of `f - mean` in the sense of `hr`.
    refine isDualFamily_ratAdeles.eq_zero_of_quotMean_mul_eq_zero h_isPer fun r
      (hr : ∀ (a : 𝔸 E) (c : ℂ), (∀ y : 𝔸 E, c * (f ↑(y + a) - mean) = f y - mean) →
        stdAddChar E (toAdele r * a) = c) ↦ ?_
    -- Such a character is `1` on the periods `idemAdele S * u`, so it is trivial.
    obtain rfl : r = 0 := eq_zero_of_forall_stdAddChar_mul_idemAdele hS fun u ↦
      Circle.ext (hr (Exchange.idemAdele S * u) 1 (by simpa using h_per 0 u))
    -- The coefficient at the trivial character is the mean of `f - mean`, which is zero.
    simp [mean, quotMean, integral_sub_average]
  exact hf_ne (Complex.ofReal_injective (sub_left_inj.1 ((h_const x).trans (h_const 0).symm)))

/-- The image of a totally complex field `E` under the embeddings `Φ w` chosen by
`PlaceEmbedding E`, one for each infinite place `w`, is dense in the product of copies of `ℂ`. -/
lemma denseRange_Φ : DenseRange (RingHom.pi Φ : E →+* NumberField.InfinitePlace E → ℂ) := by
  -- Apply strong approximation, with `S` the set of all finite places, to `(x, 0)` and pass to
  -- first components, where `Exchange.idemAdele S * u` contributes nothing.
  intro x
  have h_approx : ((x, 0) : 𝔸 E) ∈
      closure (range fun p : E × 𝔸 E ↦ toAdele p.1 + Exchange.idemAdele univ * p.2) :=
    strong_approximation univ_nonempty _
  have h_fst (r : E) (u : 𝔸 E) :
      (toAdele r + Exchange.idemAdele univ * u : 𝔸 E).1 = RingHom.pi Φ r :=
    funext fun w ↦ by simp
  refine map_mem_closure continuous_fst h_approx ?_
  rintro _ ⟨⟨r, u⟩, rfl⟩
  exact ⟨r, (h_fst r u).symm⟩

end New

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `J` be hermitian, with form h(v, w) = vᴴ J w. Suppose `x` is isotropic for h, `u` is
orthogonal to `x`, and `ς + star ς = h(u, u)`. Then the Eichler map `New.eichlerMap J x u ς` is the
matrix of an element of the unitary group `New.U J`. -/
lemma exists_unitary_eq_eichlerMap {J : Matrix n n A} {x u : n → A} {ς : A} (hJ : Jᴴ = J)
    (hxx : star x ⬝ᵥ J *ᵥ x = 0) (hux : star u ⬝ᵥ J *ᵥ x = 0)
    (hς : ς + star ς = star u ⬝ᵥ J *ᵥ u) :
    ∃ e : U J, e = eichlerMap J x u ς := by
  -- The Eichler map `e'` of `-u` and `star ς` is both the inverse of `e` and its adjoint for the
  -- form of `J`. Each matrix identity is applied to a vector and expanded.
  set e : Matrix n n A := eichlerMap J x u ς with he
  set e' : Matrix n n A := eichlerMap J x (-u) (star ς) with he'
  have hxu : star x ⬝ᵥ J *ᵥ u = 0 := by rw [← star_dotProduct_mulVec_comm hJ, hux, star_zero]
  have mul_inv : e * e' = 1 := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    simp only [he, he', ← mulVec_mulVec, one_mulVec, eichlerMap_mulVec, mulVec_add, mulVec_sub,
      mulVec_smul, mulVec_neg,
      star_neg, neg_dotProduct, hxx, hux, hxu, ← hς]
    module
  have inv_mul : e' * e = 1 := mul_eq_one_comm.1 mul_inv
  have adjoint : eᴴ * J = J * e' := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    simp only [he, he', eichlerMap, conjTranspose_sub, conjTranspose_add, conjTranspose_one,
      conjTranspose_vecMulVec, star_vecMul, hJ, star_star, star_add, star_smul, star_neg,
      ← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      ← dotProduct_mulVec, add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul]
    module
  exact ⟨⟨⟨e, e', mul_inv, inv_mul⟩,
    show eᴴ * J * e = J by rw [adjoint, mul_assoc, inv_mul, mul_one]⟩, rfl⟩

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PartnerAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rows and columns of integral matrices, primitive matrices and the law of partners

This file develops linear algebra over a subring `O` of a commutative ring `R`, for the local
computations with partner functions. The index set `n` is split by `e : b ⊕ a ≃ n`. For
`k ∈ GL n R`, `New.firstCols e k` is the matrix of the columns `b` of `k`, and
`New.invLastRows e k`, `New.invFirstRows e k` are the matrices of the rows `a` and `b` of `k⁻¹`.

## Main definitions and results

* `New.AreMatched`: two functions `Φ`, `Ψ` supported on the blocks `New.invLastRows e k` and
  `New.firstCols e k` of `k ∈ GL n O`, whose values differ by the factor `χ (det k)`.
* `New.IsPrimitiveMatrix.mul_iff`: for primitive `y`, the matrix `y * x` is primitive exactly if `x`
  is primitive.
* `New.exists_firstCols_eq_mul`: multiplying `firstCols e k` by an element of `GL b O` and
  `invLastRows e k` by an element of `GL a O` gives the blocks of another element of `GL n O`,
  whose determinant is computed.
* `New.IsValuationPair.exists_firstCols_iff`: if `New.IsValuationPair O` holds, the primitive
  matrices are the `firstCols e k` with `k` in `GL n O`.
* `New.AreMatched.lift_of_reduction`: partners over `R` lift along a surjective local homomorphism
  `O → R`; here `O` is a subring of another ring `F`.
* `New.AreMatched.left_mul`, `New.AreMatched.right_mul`: the transformation laws of two partner
  functions.

Notions from other files:
* `New.intGL n O`: the group `GL n O` as a subgroup of `GL n R`.
* `New.IsPrimitiveMatrix O y`: the matrix `y` and some left inverse of it have entries in `O`.
* `New.HasLeftInv X`: the matrix `X` has a left inverse over `R`.
* `New.liftIntegralFn π f`: the function that is `f` at the image under `π` of a matrix over `O`
  and zero at every other matrix.
* `New.IsValuationPair O`: for all `u`, `v` in `R` there is an idempotent `ε` in `O` such that `u`
  and `v` are `O`-multiples of `(1 - ε) u + ε v`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

/-! ## Invertibility detected after a local ring homomorphism -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Function

section Blocks

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-! ### Blocks of an invertible matrix and partners -/

/-- For `k` invertible and the indices split by `e : b ⊕ a ≃ n`, the columns of `k` indexed by the
block `b`. -/
abbrev firstCols : Matrix n b R := k.val.submatrix id (e ∘ Sum.inl)

/-! ### Left inverses and primitive matrices -/

/-! ### Columns of a matrix and rows of its inverse -/

end Blocks

/-! ### Lifting along a local homomorphism -/

/-! ### The laws of partners -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.LocalFactors
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.SplittingChar end GRHReadable.New.SplittingChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic generators of ideals, semilocal fields and tame local characters

The file collects local and idelic facts about number fields. For a CM field `E` it computes values
of the splitting character `υ`, and with `New.HasPrimitiveRoot5040 E` it shows that `New.Ô E` in the
finite adeles forms an adelic pair. It defines Schwartz–Bruhat functions, semilocal fields and tame
local characters, and shows that a finite product of completions is a semilocal field. An auxiliary
fact gives the valuation of natural numbers prime to one of valuation less than 1.

## Main definitions and results

* `New.exists_reduction_and_idele_generator`: a nonzero ideal `I` of `𝓞 E` has an idelic generator
  `t` in the integral finite adeles `New.Ô`, and `Ô / t Ô = 𝓞 / I`.
* `New.upsilon_toAdele`: the splitting character `υ` (`New.SplittingChar`) is trivial on the
  principal ideles.
* `New.upsilon_eq_prod_mul_of_v_eq`, `New.upsilon_eq_atUniformizer_zpow`,
  `New.upsilon_atUniformizer_mul_star`: values of `υ`, which is unramified at all finite places,
  computed from the valuations of the finite part and the values at the chosen uniformisers.
* `New.schwartzBruhat`: locally constant, compactly supported complex functions that vanish outside
  a set. `New.schwartzBruhat.comp`, `New.schwartzBruhat.isLocallyConstant_curry` and
  `New.integral_mem_of_isLocallyConstant` are tools for substituting and averaging.
* `New.SemilocalField`: conditions on a topological ring `F` that a finite product of
  non-archimedean local fields meets, with ring of integers `O` and uniformiser `ϖ`.
* `New.invOnUnits`, `New.TameLocalChar`: `χ⁻¹` cut off to the units of `O`, and the data showing
  that it comes from a primitive character (`New.Exchange.IsPrimitiveMulChar`) of the finite ring
  `O / ϖ`.

Notions from other files:
* `New.IsAdelic`: The properties of the pair Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is open, compact and
  stable under conjugation, locally a valuation ring, contains a skew element i with −i·i = 1 and an
  element of trace 1, and −1 is a norm from R.
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.SplittingChar`: a unitary Hecke character `υ` of `E` that complex conjugation inverts and
  whose value at an idele `x` with unit finite part is `∏ x_τ / |x_τ|` over the infinite places
  `τ`; `υ.atUniformizer w` is its value at the chosen uniformiser at the finite place `w`.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` and `Lib.Weil.TameGaussSum` for sources.
-/

noncomputable section

/-!
## Idelic generators and the splitting character

An adele `x` is a pair: `x.1` the infinite and `x.2` the finite components. The valuation `v` is
multiplicative, with value `exp (-1)` at a uniformiser.
-/

namespace New

open _root_.GRHReadable.New.SplittingChar _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.IsDedekindDomain _root_.Ideal.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZero _root_.Valued _root_.RingEquiv _root_.IsDedekindDomain.HeightOneSpectrum.RingEquiv

variable {E : Type*} [Field E] [CMType E] [SplittingChar E]

/-- The splitting character `υ` is trivial on the principal ideles, the images of `Eˣ`. -/
lemma upsilon_toAdele (x : Eˣ) : υ.val (x.map (toAdele (E := E)) : (𝔸 E)ˣ) = 1 := υ.2 _ ⟨x, rfl⟩

end New

/-! ## Natural numbers of valuation one -/

open _root_.Nat _root_.Nat.Coprime in
/-- If the natural number `p` has valuation less than `1` at a valuation subring `B` of a field,
then every natural number `q` prime to `p` has valuation `1` at `B`. -/
lemma Nat.Coprime.valuation_eq_one {Ω : Type*} [Field Ω] {B : ValuationSubring Ω} {p q : ℕ}
    (hpq : p.Coprime q) (hp_lt : B.valuation p < 1) : B.valuation q = 1 := by
  have hq_notMem : (q : B) ∉ IsLocalRing.maximalIdeal B :=
    Ideal.IsPrime.notMem_of_isCoprime_of_mem hpq.cast (B.coe_mem_nonunits_iff.mp hp_lt)
  exact (B.valuation_eq_one_iff q).mp (IsLocalRing.notMem_maximalIdeal.mp hq_notMem)

/-!
## The integral finite adeles as an adelic pair

The instance `New.isAdelic_Ô` lets the local results, proved for an abstract pair `R ⊆ A` with
`New.IsAdelic R`, be applied to the integral finite adeles `New.Ô E` of a CM field `E` with
`New.HasPrimitiveRoot5040 E`.
-/

/-!
## Schwartz–Bruhat spaces, semilocal fields and tame characters

Schwartz–Bruhat functions on topological spaces, then semilocal fields `F` (rings that behave like
finite products of non-archimedean local fields) and tame characters of them.
-/

section LocalDefs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

namespace New

variable {X : Type*} [TopologicalSpace X] {s : Set X} {φ : X → ℂ} {Γ Y Z : Type*}
  [TopologicalSpace Γ] [TopologicalSpace Y]

/-! ### Locally constant functions with compact support -/

/-- The space of locally constant, compactly supported complex functions on X that vanish
outside s. -/
def schwartzBruhat (s : Set X) : Submodule ℂ (X → ℂ) :=
  Submodule.ofLinearComb {f : X → ℂ | IsLocallyConstant f ∧ HasCompactSupport f ∧ f.support ⊆ s}
      ⟨0, IsLocallyConstant.zero, HasCompactSupport.zero, nofun⟩ <| by
    intro f ⟨f_const, f_compact, f_supp⟩ g ⟨g_const, g_compact, g_supp⟩ a b
    rw [Function.support_subset_iff'] at f_supp g_supp
    exact ⟨f_const.comp₂ g_const fun x y ↦ a * x + b * y, f_compact.mul_left.add g_compact.mul_left,
      Function.support_subset_iff'.2 fun x hx ↦ by simp [f_supp x hx, g_supp x hx]⟩

/-- Let `f : Y → X` be continuous with a continuous left inverse `g` that maps `s` into `t`. If
`φ` is locally constant, compactly supported and zero outside `s`, then `φ ∘ f` is locally
constant, compactly supported and zero outside `t`. -/
lemma schwartzBruhat.comp [T2Space X] {t : Set Y} (hφ : φ ∈ schwartzBruhat s) {f : Y → X}
    (g : X → Y) (hgf : g.LeftInverse f) (hs : s.MapsTo g t)
    (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    φ ∘ f ∈ schwartzBruhat t := by
  obtain ⟨h_const, h_compact, h_supp⟩ := hφ
  -- `f` is a closed embedding, having the continuous left inverse `g`;
  -- if `φ (f y) ≠ 0` then `f y ∈ s`, so `y = g (f y) ∈ t`
  exact ⟨h_const.comp_continuous hf, h_compact.comp_isClosedEmbedding (hgf.isClosedEmbedding hg hf),
    fun y hy ↦ by simpa [hgf y] using hs (h_supp hy)⟩

/-! ### Semilocal fields and their characters -/

open _root_.GRHReadable.New.SemilocalField

attribute [instance] TameLocalChar.commRing

end New

end LocalDefs

/-!
## Finite products of completions

For a finite set `P` of finite places of a number field `E`, the product `New.LocProd` of the
completions `New.LocField` at `P` satisfies the conditions `New.SemilocalField`.
-/

namespace New

open _root_.Valued _root_.Subring

variable {E : Type} [Field E] [NumberField E] (P : Finset (FinPlace E))

variable {P}

/-- The product of the completions at the places in `P` is a semilocal field: `O` is the product of
the local rings of integers and `ϖ` is the family of the chosen uniformisers. -/
noncomputable instance instSemilocalFieldLocProd : SemilocalField (LocProd P) where
  O := .copy (⨅ i : P, v.integer.comap (Pi.evalRingHom (fun w : P ↦ LocField w.val) i))
    (Set.univ.pi fun i : P ↦ (LocInt i.val : Set (LocField i.val))) <| by
      ext x
      simp [v.mem_integer_iff, mem_LocInt]
  ϖ := MulEquiv.piUnits.symm fun i : P ↦ uniformizer i.val
  ϖ_mem i _ := by simp +decide [mem_LocInt]
  isCompact_O := isCompact_univ_pi fun i : P ↦ isCompact_LocInt i.val
  volume_O := (MeasureTheory.volume_pi_pi _).trans (by simp)
  isOpen_O := isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_integer (LocField i.val)
  isTopologicallyNilpotent_ϖ :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_zero_pow_of_v_lt_one (by simp +decide)
  isValuationPair a b := by
    -- the idempotent `e` and the two multipliers `y` and `z` are chosen componentwise
    have h_local (i : P) : ∃ e ∈ LocInt i.val, ∃ y ∈ LocInt i.val, ∃ z ∈ LocInt i.val,
        e * e = e ∧ y * (a i - e * (a i - b i)) = a i ∧ z * (a i - e * (a i - b i)) = b i := by
      obtain ⟨e, he_idem, he_le⟩ := isValuationPair_valuationSubring (LocInt i.val) (a i) (b i)
      simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        at he_le
      obtain ⟨⟨y, hy⟩, z, hz⟩ := he_le
      exact ⟨e, e.prop, y, y.prop, z, z.prop, he_idem, hy, hz⟩
    choose e he_mem y hy_mem z hz_mem he_idem hy hz using h_local
    refine ⟨⟨e, fun i _ ↦ he_mem i⟩, funext he_idem, ?_⟩
    simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨⟨⟨y, fun i _ ↦ hy_mem i⟩, funext hy⟩, ⟨z, fun i _ ↦ hz_mem i⟩, funext hz⟩

/-- An element of the product of the completions at `P` lies in the ring of integers `O` exactly
when each of its components has valuation at most `1`. -/
lemma mem_O_locProd {x : LocProd P} : x ∈ SemilocalField.O ↔ ∀ i : P, v (x i) ≤ 1 := Set.mem_univ_pi

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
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

section FirstMinimum

open _root_.EuclideanSpace _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-- A rational vector `a` is zero if its adelic coordinates `V.vecAtPoint a = x⁻¹ a` (`x` the point
of `V`) vanish at one infinite place `w`; `z.1 w` is the component at `w` of an adele `z`. -/
lemma eq_zero_of_vecAtPoint_fst_eq_zero {a : n → E} {w : NumberField.InfinitePlace E}
    (h : (fun i : n ↦ (V.vecAtPoint a i).1 w) = 0) :
    a = 0 := by
  -- Multiply by the point `V.x`, which takes `V.vecAtPoint a` back to the rational vector `a`.
  have h_vec : V.x.val *ᵥ V.vecAtPoint a = toAdele ∘ a := by simp [vecAtPoint]
  ext i
  have h_place := congrArg (fun v : n → 𝔸 E ↦ (v i).1 w) h_vec
  simpa [mulVec, dotProduct, fst_sum, fun j ↦ congrFun h j] using h_place.symm

/-! ### The first minimum and comparison of lengths -/

/-! ### Lower bounds for the first minimum -/

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.IdelicThetaSum
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic theta sums over principal ideles as Riemann sums

This file proves the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles. It writes theta sums as Riemann sums over the image of `K`. It shows that
`thetaSum d (r / 3) b` depends, up to an error, only on the module of `b`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le_mul_rpow`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * thetaSum d r b` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

section IdelicThetaSum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric _root_.NumberField.mixedEmbedding _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.Module _root_.Algebra _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.ContinuousLinearMap _root_.MeasureTheory.Measure.ContinuousLinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Continuous _root_.Continuous _root_.Real

namespace New.ZetaIntegral

/-! ### The principal ideles, the module and the test function -/

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

instance instPolishSpaceMixedSpaceOfNumberField_solutions {K : Type*} [Field K] [NumberField K] :
    PolishSpace (mixedSpace K) :=
  inferInstanceAs (PolishSpace (({w : _root_.NumberField.InfinitePlace K // w.IsReal} → ℝ) ×
    ({w : _root_.NumberField.InfinitePlace K // w.IsComplex} → ℂ)))

/-! ### Continuity, scaling and supports -/

open scoped _root_.Classical in
/-- Multiplication by an idele `a` on `mixedSpace K × 𝔸f K` takes the Haar measure `volume` to
`(ideleModule a)⁻¹ • volume`. -/
lemma measurePreserving_idele_mul :
    MeasurePreserving (a.map val val * ·) volume (ENNReal.ofReal (ideleModule a)⁻¹ • volume) := by
  -- Multiplication scales the Haar measure by the inverse module on each of the two factors.
  have h_inf : MeasurePreserving (a.fst.val * ·) volume
      (ENNReal.ofReal |(norm ℝ a.fst.val)⁻¹| • volume) :=
    ⟨by fun_prop, map_linearMap_addHaar_eq_smul_addHaar volume (a.fst.map (norm ℝ)).ne_zero⟩
  have h_fin : MeasurePreserving (a.snd.val * ·) volume
      (ENNReal.ofReal (finIdeleAbs a.snd)⁻¹ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← genIndex_eq_inv_finIdeleAbs, genIndex_eq_inv_distribHaarChar]
    exact map_smul_eq_inv_distribHaarChar_smul (A := 𝔸f K) a.snd
  have h_module : ideleModule a = |norm ℝ a.fst.val| * finIdeleAbs a.snd := rfl
  have h_measure : ENNReal.ofReal (ideleModule a)⁻¹ • (volume : Measure (mixedSpace K × 𝔸f K)) =
      (ENNReal.ofReal |(norm ℝ a.fst.val)⁻¹| • volume).prod
        (ENNReal.ofReal (finIdeleAbs a.snd)⁻¹ • volume) := by
    rw [prod_smul_left, prod_smul_right, smul_smul, ← Measure.volume_eq_prod,
      ← ENNReal.ofReal_mul (abs_nonneg _), h_module, _root_.mul_inv, abs_inv]
  rw [h_measure]
  exact h_inf.prod h_fin

open scoped _root_.Classical in
/-- Where `adelicTent r d` is nonzero, the infinite part is within `r` of `1` and `d` times the
finite part minus `1` is integral. -/
lemma dist_le_and_mem_of_adelicTent_ne_zero {x : mixedSpace K × 𝔸f K}
    (hx : adelicTent r d x ≠ 0) : dist x.fst 1 ≤ r ∧ d.val * (x.snd - 1) ∈ Ô K := by
  grind [adelicTent]

/-- The tent `adelicTent r d`, composed with multiplication by an idele `a`, has compact support. -/
lemma hasCompactSupport_adelicTent_mul :
    HasCompactSupport (fun x : mixedSpace K × 𝔸f K ↦ adelicTent r d (a.map val val * x)) := by
  classical
  -- `adelicTent r d` vanishes off the product of a closed ball and a translate of `d⁻¹ Ô`;
  -- multiplication by a unit is a homeomorphism.
  have h_inf : IsCompact ((a.fst • ·) ⁻¹' closedBall (1 : mixedSpace K) r) :=
    (isCompact_closedBall 1 r).preimage_smul a.fst
  have h_fin : IsCompact ((a.snd • ·) ⁻¹' ((· + 1) '' ((d • ·) ⁻¹' (Ô K : Set (𝔸f K))))) :=
    ((isCompact_Ô.preimage_smul d).image (continuous_add_const 1)).preimage_smul a.snd
  refine .intro (h_inf.prod h_fin) fun x ↦ not_imp_comm.mp fun h_ne ↦ ?_
  obtain ⟨h_dist, h_mem⟩ := dist_le_and_mem_of_adelicTent_ne_zero r d h_ne
  exact ⟨h_dist, a.snd.val * x.snd - 1, h_mem, sub_add_cancel _ _⟩

open scoped _root_.Classical in
/-- Moving `x` by `w` with `‖w.1‖ ≤ ε * r / 3` and `d * w.2` integral, and lowering the tent from
`r / 3` to `(r - ε * r) / 3`, changes `adelicTent` by at most `ε * adelicTent r d x`. -/
lemma abs_adelicTent_add_sub_le {ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (x w : mixedSpace K × 𝔸f K)
    (hw_norm : ‖w.fst‖ ≤ ε * r / 3) (hw_mem : d.val * w.snd ∈ Ô K) :
    |adelicTent ((r - ε * r) / 3) d (x + w) - adelicTent (r / 3) d x| ≤ ε * adelicTent r d x := by
  -- The finite conditions of the three tents agree, as `d * w.2` is integral; at the infinite
  -- part the distance to `1` moves by at most `‖w.1‖` (`abs_max_sub_max_le_mul_max`).
  have h_dist : |dist (x.fst + w.fst) 1 - dist x.fst 1| ≤ ε * r / 3 :=
    (abs_dist_sub_le (x.fst + w.fst) x.fst 1).trans ((dist_self_add_left _ _).trans_le hw_norm)
  have h_mem_iff : d.val * (x.snd + w.snd - 1) ∈ Ô K ↔ d.val * (x.snd - 1) ∈ Ô K := by
    rw [add_sub_right_comm, mul_add, add_mem_cancel_right hw_mem]
  simp only [adelicTent, Prod.fst_add, Prod.snd_add, h_mem_iff]
  split_ifs
  · exact abs_max_sub_max_le_mul_max hr hε h_dist
  · simp

open scoped _root_.Classical in
/-- The box `ball 0 ρ ×ˢ d⁻¹ Ô` in `mixedSpace K × 𝔸f K`: the points whose infinite part has norm
less than `ρ` and whose finite part times `d` is integral. -/
def adelicBox (ρ : ℝ) : Set (mixedSpace K × 𝔸f K) :=
  ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' (Ô K : Set (𝔸f K)))

open scoped _root_.Classical in
lemma isOpen_adelicBox (ρ : ℝ) : IsOpen (adelicBox d ρ) :=
  isOpen_ball.prod (isOpen_Ô.preimage (continuous_const_mul d.val))

open scoped _root_.Classical in
/-- Blichfeldt's lemma for ideles. Let `F` be a fundamental domain for `K` in
`mixedSpace K × 𝔸f K`, and suppose the preimage, under multiplication by `a`, of the box
`ball 0 ρ ×ˢ d⁻¹ Ô` has more volume than `F`. Then for some principal idele `γ` the idele `a * γ`
has infinite part of norm less than `2 * ρ`, and `d` times its finite part is integral. -/
lemma exists_principal_mul_mem_box {F : Set (mixedSpace K × 𝔸f K)} {ρ : ℝ}
    (hF :
      IsAddFundamentalDomain ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range F)
    (h_vol : volume F <
      volume ((a.map val val * ·) ⁻¹' ball (0 : mixedSpace K) ρ ×ˢ ((d.val * ·) ⁻¹' Ô K))) :
    ∃ γ : principalIdeles K,
      ‖((a * γ.val).map val val).fst‖ < 2 * ρ ∧ d.val * ((a * γ.val).map val val).snd ∈ Ô K := by
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  have : IsAddHaarMeasure (volume : Measure (mixedSpace K × 𝔸f K)) := prod.instIsAddHaarMeasure ..
  have : Countable j.range := (countable_range j).to_subtype
  let S : Set (mixedSpace K × 𝔸f K) := (a.map val val * ·) ⁻¹' adelicBox d ρ
  have hS : MeasurableSet S :=
    (measurePreserving_idele_mul a).measurable (isOpen_adelicBox d ρ).measurableSet
  -- Two points `x` and `y + x` of the preimage `S` differ by a nonzero `y ∈ K`.
  have h_blichfeldt : ∃ x ∈ S, ∃ x' ∈ S, ∃ z : j.range, z ≠ 0 ∧ z +ᵥ x = x' :=
    hF.exists_ne_zero_vadd_eq hS.nullMeasurableSet h_vol
  obtain ⟨x, hx_mem, _, hy_mem, ⟨_, y, rfl⟩, hy_ne, rfl⟩ := h_blichfeldt
  obtain ⟨hx_inf, hx_fin⟩ :
      dist (a.fst.val * x.fst) 0 < ρ ∧ d.val * (a.snd.val * x.snd) ∈ Ô K := hx_mem
  obtain ⟨hy_inf, hy_fin⟩ :
      dist (a.fst.val * (mixedEmbedding K y + x.fst)) 0 < ρ ∧
        d.val * (a.snd.val * (algebraMap K (𝔸f K) y + x.snd)) ∈ Ô K := hy_mem
  have hy_ne_zero : y ≠ 0 := fun hy ↦ hy_ne (Subtype.ext (by simp [hy]))
  -- `γ` is the principal idele of `y`; the difference of the two images is `a * γ`.
  let γ : principalIdeles K := ⟨_, .mk0 y hy_ne_zero, rfl⟩
  refine ⟨γ, ?_, ?_⟩
  · calc ‖a.fst.val * mixedEmbedding K y‖
        = dist (a.fst.val * (mixedEmbedding K y + x.fst)) (a.fst.val * x.fst) := by simp [mul_add]
      _ < ρ + ρ := (dist_triangle_right _ _ 0).trans_lt (add_lt_add hy_inf hx_inf)
      _ = 2 * ρ := (two_mul ρ).symm
  · change d.val * (a.snd.val * algebraMap K (𝔸f K) y) ∈ Ô K
    simpa [mul_add] using (Ô K).sub_mem hy_fin hx_fin

/-! ### Theta sums as Riemann sums over the image of `K` -/

/-- A principal idele, as a point of `mixedSpace K × 𝔸f K`, lies in the image of `K`. -/
lemma map_val_val_mem_range_of_mem_principalIdeles {b : (mixedSpace K)ˣ × (𝔸f K)ˣ}
    (hb : b ∈ principalIdeles K) :
    b.map val val ∈ ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range := by
  obtain ⟨x, rfl⟩ := hb
  exact ⟨x, rfl⟩

/-- A principal idele, as an element of the image of `K` in `mixedSpace K × 𝔸f K`. -/
def principalIdelesToRange :
    principalIdeles K → ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range :=
  Subtype.map (fun b ↦ b.map val val) fun _ ↦ map_val_val_mem_range_of_mem_principalIdeles

lemma principalIdelesToRange_injective :
    Function.Injective (principalIdelesToRange (K := K)) :=
  Subtype.map_injective _ (val_injective.prodMap val_injective)

/-- If the image of `K` in `mixedSpace K × 𝔸f K` is discrete, so are the principal ideles: they map
continuously and injectively to it. -/
lemma discreteTopology_principalIdeles
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range) :
    DiscreteTopology (principalIdeles K) :=
  .of_continuous_injective (f := principalIdelesToRange)
    ((continuous_val.prodMap continuous_val).subtype_map _) principalIdelesToRange_injective

/-- Let the image of `K` in `mixedSpace K × 𝔸f K` be discrete. For `ρ ≤ 1`, an idele `b` and a
principal idele `γ`, the sum of `adelicTent ρ d` at the points `b * γ * y`, `y` in the image of
`K`, is its sum at the points `γ' * b`, `γ'` principal. The term of `y = 0` vanishes, and the
nonzero `y` are the principal ideles. -/
lemma hasSum_adelicTent_mul_range
    (h_disc :
      DiscreteTopology ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range)
    {ρ : ℝ} (hρ : ρ ≤ 1) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) (γ : principalIdeles K) :
    HasSum (fun y : ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom.range ↦
        adelicTent ρ d ((b * γ.val).map val val * y))
      (∑' γ' : principalIdeles K, adelicTent ρ d ((γ'.val * b).map val val)) := by
  classical
  let j : K →+ mixedSpace K × 𝔸f K := ((mixedEmbedding K).prod (algebraMap K (𝔸f K))).toAddMonoidHom
  let f : mixedSpace K × 𝔸f K → ℝ := fun x ↦ adelicTent ρ d ((b * γ.val).map val val * x)
  -- `g` identifies the principal ideles with the nonzero elements of `j.range`, and `f 0 = 0`.
  let g : principalIdeles K → j.range := principalIdelesToRange
  have h_support : (Function.support fun y : j.range ↦ f y) ⊆ Set.range g := by
    rintro ⟨_, y, rfl⟩ hy
    have hy_ne_zero : y ≠ 0 := fun hy_zero ↦ hy (by simp [f, hy_zero, hρ])
    exact ⟨⟨_, .mk0 y hy_ne_zero, rfl⟩, rfl⟩
  -- Only finitely many points of the discrete `j.range` lie in the compact support of `f`.
  have h_fin_supp : Function.HasFiniteSupport fun y : j.range ↦ f y :=
    tendsto_coe_cofinite_of_isDiscrete _ ⟨h_disc⟩ <|
      Filter.mem_cocompact'.mpr ⟨_, hasCompactSupport_adelicTent_mul ρ d (b * γ), subset_closure⟩
  rw [(summable_of_hasFiniteSupport h_fin_supp).hasSum_iff]
  calc ∑' y : j.range, f y
      = ∑' γ' : principalIdeles K, f (g γ') :=
        (principalIdelesToRange_injective.tsum_eq h_support).symm
    _ = ∑' γ' : principalIdeles K, adelicTent ρ d (((γ * γ').val * b).map val val) := by
      refine tsum_congr fun γ' ↦ ?_
      change adelicTent ρ d ((b * γ.val * γ'.val).map val val) = _
      rw [Subgroup.coe_mul, mul_assoc, mul_comm b]
    _ = ∑' γ' : principalIdeles K, adelicTent ρ d ((γ'.val * b).map val val) :=
      (Equiv.mulLeft γ).tsum_eq fun γ' ↦ adelicTent ρ d ((γ'.val * b).map val val)

open scoped _root_.Classical in
/-- Multiplication by an idele `b`: for `t > 0`, the preimage of `adelicBox d (t * ρ)` has
`(ideleModule b)⁻¹ * t ^ [K : ℚ]` times the volume of `adelicBox d ρ`. -/
lemma volume_preimage_idele_mul_adelicBox {t ρ : ℝ} (ht : 0 < t) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    volume ((b.map val val * ·) ⁻¹' adelicBox d (t * ρ)) =
      ENNReal.ofReal ((ideleModule b)⁻¹ * t ^ finrank ℚ K) * volume (adelicBox d ρ) := by
  rw [(measurePreserving_idele_mul b).measure_preimage (isOpen_adelicBox d _).nullMeasurableSet,
    Measure.smul_apply, _root_.smul_eq_mul, ENNReal.ofReal_mul (by simp [le_of_lt]), mul_assoc]
  simp only [adelicBox, Measure.volume_eq_prod (mixedSpace K) (𝔸f K), Measure.prod_prod,
    addHaar_ball_mul_of_pos volume (0 : mixedSpace K) ht ρ, mixedEmbedding.finrank, mul_assoc]

/-- The theta sum of radius `ρ` at an idele `b`: the sum of the tent `adelicTent ρ d` over the coset
of `b` modulo the principal ideles. -/
def thetaSum (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℝ :=
  ∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * b).map val val)

end New.ZetaIntegral

end IdelicThetaSum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.ZetaIntegral end GRHReadable.New.ZetaIntegral
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Analyticity at 1 of L-functions of nontrivial Hecke characters

This file proves that partial Hecke `L`-functions `New.eulerProd (heckeCoeff ψ S)` of nontrivial
characters extend analytically to `s = 1`. Here `ψ` satisfies `New.IsHeckeOfType ψ n`, `S` is a
finite set of primes, and only real `s ≥ 1` is treated. The file combines the theta-sum estimate
of `Lib.ClassField.HeckeL.IdelicThetaSum` with the finite-place half of Tate's thesis. This yields
three results: analyticity at `1`, a prime density statement and, for `ψ ^ 2 ≠ 1`, nonvanishing
on `[1, ∞)`. Valuations are multiplicative: `v x ≤ 1` means integral.

## Main definitions and results

* `New.IsHeckeOfType.integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul`: the integral of `f ψ |·| ^ s`
  over the finite ideles is the partial `L`-function of `ψ` times a volume;
  `New.IsHeckeOfType.tate_integral` adds that this volume is nonzero.
* `New.IsHeckeOfType.exists_analyticAt_one_eulerProd`: for `ψ ≠ 1` the partial `L`-function extends
  analytically to a neighbourhood of `1`.
* `New.IsHeckeOfType.exists_hasPrimeDensity`: for `ψ ≠ 1` the partial `L`-function is continuous on
  `[1, ∞)`, and the values of `ψ` have mean `-m` over the primes of degree one, for some natural
  number `m`.
* `New.IsHeckeOfType.eulerProd_ne_zero`: for `ψ ^ 2 ≠ 1` the partial `L`-function has no zero on
  `[1, ∞)`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity. `New.ZetaIntegral.ideleModule`: the module of an idele.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.
  `New.ZetaIntegral.adelicTent r d`: a tent of radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.eulerProd`: The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with
  `q = v.q` the norm of `v`, as a function of real `s > 1`; at `s = 1` it is the limit from the
  right, if that exists.
* `New.IsHeckeOfType ψ n`: the character `ψ` of the finite ideles is the finite part of a Hecke
  character of type `n`: its kernel is open and `ψ x * ∏_w (Φ_w x / |Φ_w x|) ^ (n w) = 1` on `Kˣ`.
* `New.heckeCoeff ψ S`: the function on finite places sending `v ∉ S` to the value of `ψ` at the
  local idele of the chosen uniformiser at `v`, and `v ∈ S` to `0`.

## Relation to the literature

Known result: Hecke L-functions with Euler product, continuation to s = 1, non-vanishing and prime
densities. Only real s is treated, and a non-trivial character of integral angular type is continued
to a neighbourhood of 1 from Tate's integral by a Riemann sum instead of Poisson summation.
Non-vanishing is proved only when the square of the character is non-trivial, and densities are
taken over primes of degree one, with bounded error. Source: J. Tate, Fourier analysis in number
fields and Hecke's zeta-functions, 1950, in Cassels–Fröhlich ch. XV, §4.4–4.5; J. Milne, Class Field
Theory, VI 4.8–4.9 (finite order); S. Lang, Algebraic Number Theory (non-vanishing); Titchmarsh,
Theory of the Riemann zeta-function, §2.11 (the Riemann-sum continuation is Müntz's formula over ℚ).
-/

noncomputable section

section HeckeContinuation

open _root_.NumberField _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Function _root_.IsDedekindDomain

namespace New

variable {K : Type*} [Field K] [NumberField K] {ψ : (𝔸f K)ˣ →* ℂˣ}

/-- For a Haar measure `μ` and an open set `V` containing `1`, the volume of `Ô^× ∩ V` is nonzero.
Here `Ô^× = idelesUnitOff ∅` is the group of unit ideles. -/
lemma measureReal_idelesUnitOff_empty_inter_ne_zero (μ : Measure (𝔸f K)ˣ) [μ.IsHaarMeasure]
    {V : Set (𝔸f K)ˣ} (hV : IsOpen V) (hV_one : 1 ∈ V) :
    μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) ≠ 0 := by
  -- The set is open, nonempty and inside a compact set, so its measure is finite and nonzero.
  rw [measureReal_ne_zero_iff
    (measure_inter_ne_top_of_left_ne_top isCompact_idelesUnitOff_empty.measure_ne_top)]
  exact ((isOpen_idelesUnitOff ∅).inter hV).measure_ne_zero μ ⟨1, one_mem _, hV_one⟩

/-- Let `μ` be a left-invariant measure on a group `G`, and `W` a measurable set with
`μ.real W ≠ 0`. If `c` has sum `a` over a countable type `ι`, then for all `t : ι → G` the function
`x ↦ ∑' i, c i * W.indicator 1 (t i * x)` has integral `a * μ.real W`: every translate of the
indicator of `W` has integral `μ.real W`. -/
theorem _root_.GRHReadable.MeasureTheory.integral_tsum_mul_indicator_mul_left_of_hasSum {G ι : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [Countable ι] {W : Set G} (hW : MeasurableSet W) (hW_vol : μ.real W ≠ 0) {c : ι → ℂ} {a : ℂ}
    (hc : HasSum c a) (t : ι → G) :
    ∫ x : G, ∑' i : ι, c i * W.indicator 1 (t i * x) ∂μ = a * μ.real W := by
  have h_translate (i : ι) : ∫ x, W.indicator (1 : G → ℂ) (t i * x) ∂μ = μ.real W := by
    simp [hW, integral_mul_left_eq_self, Pi.one_def]
  have h_int (i : ι) : Integrable (fun x ↦ c i * W.indicator (1 : G → ℂ) (t i * x)) μ :=
    .const_mul (.of_integral_ne_zero (by simp [h_translate, hW_vol])) (c i)
  have h_sum : Summable fun i ↦ ∫ x, ‖c i * W.indicator (1 : G → ℂ) (t i * x)‖ ∂μ := by
    simpa [hW, integral_const_mul, integral_mul_left_eq_self, Pi.one_def,
      norm_indicator_eq_indicator_norm] using hc.summable.norm.mul_right (μ.real W)
  rw [← integral_tsum_of_summable_integral_norm h_int h_sum]
  simp [integral_const_mul, h_translate, hc.tsum_eq, tsum_mul_right]

open scoped _root_.Classical in
open _root_.Real _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set in
/-- Let `f` vanish unless `x` is integral outside `S` and a unit at `S`, let `f` take equal values
at integral ideles with the same components at `S`, and let `χ` take the value `heckeCoeff ψ S w` at
each prime `w`. Then multiplying an integral `x` by the uniformiser at `w` (keeping it integral)
multiplies `f x * ψ x * |x| ^ s` by `χ w * w.q ^ (-s)`. -/
lemma mul_finIdeleAbs_rpow_locIdele_uniformizer_mul {S : Set (FinPlace K)} {f : (𝔸f K)ˣ → ℂ}
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x)
    {χ : Ideal (𝓞 K) →* ℂ} (hχ_prime : ∀ w : FinPlace K, χ w.asIdeal = heckeCoeff ψ S w)
    (s : ℝ) (w : FinPlace K) {x : (𝔸f K)ˣ} (hx : x.val ∈ Ô K)
    (hx_unif : (locIdele w (uniformizer w) * x).val ∈ Ô K) :
    f (locIdele w (uniformizer w) * x) * ψ (locIdele w (uniformizer w) * x) *
        (finIdeleAbs (locIdele w (uniformizer w) * x) ^ s : ℝ) =
      χ w.asIdeal * w.q ^ (-s : ℂ) * (f x * ψ x * (finIdeleAbs x ^ s : ℝ)) := by
  by_cases hw : w ∈ S
  · -- At `w ∈ S` both sides vanish: `locIdele w (uniformizer w) * x` is not a unit at `w`, and
    -- `χ w = 0`.
    have h_lt : v ((locIdele w (uniformizer w) * x).val w) < 1 := by
      -- `↓` applies the lemma before simp computes `v (uniformizer w * _)` as a product.
      simpa [↓← v_uniformizer_inv_mul_le_one_iff] using mem_Ô.mp hx w
    have h_zero : f (locIdele w (uniformizer w) * x) = 0 := by
      by_contra h_ne
      exact h_lt.ne ((h_supp _ h_ne).right w hw)
    simp [h_zero, hχ_prime, heckeCoeff, hw]
  · -- At `w ∉ S` the value of `f` does not change, and `|locIdele w (uniformizer w)| = w.q⁻¹`.
    have h_same : f (locIdele w (uniformizer w) * x) = f x :=
      h_local x _ hx hx_unif fun u hu ↦ by simp [ne_of_mem_of_not_mem hu hw]
    have h_abs : finIdeleAbs (locIdele w (uniformizer w)) = (w.q : ℝ)⁻¹ := by
      simp [norm_locField_eq_q_zpow]
    have h_abs_rpow : finIdeleAbs (locIdele w (uniformizer w) * x) ^ s =
        (w.q : ℝ) ^ (-s) * finIdeleAbs x ^ s := by
      rw [map_mul, h_abs, mul_rpow (by positivity) (by simp [finIdeleAbs]),
        inv_rpow (by positivity), ← rpow_neg (by positivity)]
    have h_coeff : χ w.asIdeal = ψ (locIdele w (uniformizer w)) := by
      simp [hχ_prime, heckeCoeff, hw]
    rw [h_same, h_abs_rpow, h_coeff, map_mul, ofReal_mul, ofReal_cpow (by positivity)]
    push_cast
    ring

open _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.FractionalIdeal in
/-- A nonzero fractional ideal `J` of `𝓞 K` whose exponent `count K w J` is nonnegative at every
prime `w` is an integral ideal. -/
lemma exists_eq_coeIdeal_of_count_nonneg {J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
    (hJ : J ≠ 0) (h_count : ∀ w : FinPlace K, 0 ≤ count K w J) :
    ∃ I : Ideal (𝓞 K), J = I := by
  -- `J` is the product of the powers `w ^ count K w J`, all with natural exponents.
  refine ⟨∏ᶠ w : FinPlace K, w.asIdeal ^ (count K w J).toNat, ?_⟩
  calc J = ∏ᶠ w : FinPlace K,
          (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ ((count K w J).toNat : ℤ) := by
        simp only [Int.toNat_of_nonneg (h_count _), finprod_heightOneSpectrum_factorization' K hJ]
    _ = _ := by
      -- `↓` turns `x ^ (n : ℤ)` into `x ^ n` before simp rewrites the cast of `toNat` as `max · 0`.
      simp [↓zpow_natCast, ← coeIdeal_pow, ← coeIdeal_finprod]

/-- Let `K` be a number field and `d` a homomorphism from the finite ideles `(𝔸f K)ˣ` to the group
of nonzero fractional ideals of `𝓞 K`. Suppose that an idele `a` is integral at a finite place `w`
exactly when the exponent `count K w (d a)` of the prime `w` in `d a` is nonnegative. Let `S` be a
set of finite places and `x` an idele that is integral at each `w ∉ S` and a unit at each `w ∈ S`.
Then the fractional ideal `d x` is an ideal of `𝓞 K`. Here `a.val w` is the component of `a` in the
completion of `K` at `w`, and the valuation `Valued.v` is multiplicative: `≤ 1` means integral and
`= 1` means a unit. -/
lemma exists_divisor_eq_coeIdeal_of_supp {K : Type*} [Field K] [NumberField K]
    {d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ}
    (hd_count : ∀ (a : (𝔸f K)ˣ) (w : FinPlace K),
      Valued.v (a.val w) ≤ 1 ↔ 0 ≤ FractionalIdeal.count K w (d a).val)
    {S : Set (FinPlace K)} {x : (𝔸f K)ˣ}
    (hx_integral : ∀ w : FinPlace K, w ∉ S → Valued.v (x.val w) ≤ 1)
    (hx_unit : ∀ w : FinPlace K, w ∈ S → Valued.v (x.val w) = 1) :
    ∃ I : Ideal (𝓞 K), (d x).val = (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  -- A unit is integral, so `x` is integral at every place and all exponents of `d x` are `≥ 0`.
  have h_integral (w : FinPlace K) : Valued.v (x.val w) ≤ 1 := by
    by_cases hw : w ∈ S
    · exact (hx_unit w hw).le
    · exact hx_integral w hw
  have h_count (w : FinPlace K) : 0 ≤ FractionalIdeal.count K w (d x).val :=
    (hd_count x w).mp (h_integral w)
  exact exists_eq_coeIdeal_of_count_nonneg (d x).ne_zero h_count

namespace IsHeckeOfType

variable [PlaceEmbedding K] {n : InfinitePlace K → ℤ} {S : Set (FinPlace K)}
  (h : IsHeckeOfType ψ n) (hS : S.Finite)

attribute [local fun_prop] Continuous.rpow_const

lemma isOpen_ker (hψ : IsHeckeOfType ψ n) : ψ.ker.IsOpen := hψ.left

/-- The defining identity of `IsHeckeOfType ψ n` at `x ∈ Kˣ`. -/
lemma apply_principalIdele_mul_prod_eq_one (hψ : IsHeckeOfType ψ n) (x : Kˣ) :
    (ψ (principalIdele x) : ℂ) * ∏ w : InfinitePlace K, (Φ w x.val / ‖Φ w x‖) ^ n w = 1 :=
  hψ.right x

/-- Let `ψ` satisfy `IsHeckeOfType ψ n`: its kernel is open, and
`ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` for `x ∈ Kˣ`. Then `ψ x` has absolute value one for
every finite idele `x`. -/
lemma norm_eq_one (hψ : IsHeckeOfType ψ n) (x : (𝔸f K)ˣ) : ‖(ψ x).val‖ = 1 := by
  -- The kernel `H` of `|ψ|` is open and contains `K^×`, so has finite index
  -- (`finiteIndex_idele_subgroup_of_isOpen`): `|ψ x|` is a nonnegative real root of unity.
  let H : Subgroup (𝔸f K)ˣ := (normHom.toMonoidHom.comp (Units.coeHom ℂ)).ker.comap ψ
  have h_ker_le : ψ.ker ≤ H := fun y hy ↦ by simp [H, MonoidHom.mem_ker.mp hy]
  have h_principal (y : Kˣ) : principalIdele y ∈ H := by
    -- Take norms in the defining identity; each factor `Φ w y / ‖Φ w y‖` has norm one.
    simpa [H] using congrArg norm (hψ.apply_principalIdele_mul_prod_eq_one y)
  have h_index : H.FiniteIndex := finiteIndex_idele_subgroup_of_isOpen H
    (ψ.ker.isOpen_mono h_ker_le hψ.isOpen_ker) fun y _ ↦ h_principal y
  have h_pow : ‖(ψ x : ℂ)‖ ^ H.index = 1 := by simpa [H] using H.pow_index_mem x
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h_index.index_ne_zero).mp h_pow

lemma norm_heckeCoeff_le (hψ : IsHeckeOfType ψ n) (v : FinPlace K) : ‖heckeCoeff ψ S v‖ ≤ 1 := by
  rw [← hψ.norm_eq_one (locIdele v (uniformizer v))]
  exact norm_indicator_le_norm_self (fun w : FinPlace K ↦ (ψ (locIdele w (uniformizer w)) : ℂ)) v

open _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.UniqueFactorizationMonoid in
/-- Let `ψ` satisfy `IsHeckeOfType ψ n`. The values `heckeCoeff ψ S` at the primes extend to a
completely multiplicative function `χ` on the ideals of `𝓞 K` with `χ ⊥ = 0` and `‖χ I‖ ≤ 1`. -/
lemma exists_monoidHom_asIdeal_eq_heckeCoeff (hψ : IsHeckeOfType ψ n) (S : Set (FinPlace K)) :
    ∃ χ : Ideal (𝓞 K) →* ℂ, χ ⊥ = 0 ∧
      (∀ w : FinPlace K, χ w.asIdeal = heckeCoeff ψ S w) ∧ ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1 := by
  let χ : Ideal (𝓞 K) →* ℂ :=
    { toFun I :=
        if I = 0 then 0 else ((normalizedFactors I).map (asIdeal.extend (heckeCoeff ψ S) 0)).prod
      map_one' := by
        -- `↓` applies `normalizedFactors_one` before simp rewrites the ideal `1` as `⊤`.
        simp [↓normalizedFactors_one]
      map_mul' := by aesop (add simp normalizedFactors_mul) }
  have hχ_prime (w : FinPlace K) : χ w.asIdeal = heckeCoeff ψ S w := by
    simp [χ, ne_bot, asIdeal_injective, normalizedFactors_irreducible, irreducible]
  refine ⟨χ, by simp [χ], hχ_prime, fun I ↦ ?_⟩
  -- The bound `‖χ I‖ ≤ 1` holds on the primes, so on all ideals by multiplicativity.
  induction I using induction_on_prime with
  | h₁ => simp [χ]
  | h₂ u hu => rw [hu.eq_one, map_one, norm_one]
  | h₃ J p hJ_ne hp hJ =>
    obtain ⟨w, rfl⟩ : ∃ w : FinPlace K, w.asIdeal = p := ⟨ofPrime hp, rfl⟩
    grw [map_mul, norm_mul, hJ, mul_one, hχ_prime, hψ.norm_heckeCoeff_le]

open scoped _root_.Classical in
open _root_.Real _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.UniqueFactorizationMonoid _root_.FractionalIdeal _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set in
/-- Tate's zeta integral over the finite ideles. Let `ψ` be the finite part of a Hecke character of
type `n`, `μ` a Haar measure on the finite ideles, and `V ∋ 1` open. Let `f` be supported on the
ideles integral outside `S` and units at `S`, with `f ψ` the indicator of `V` on the unit ideles
`Ô^× = idelesUnitOff ∅`, and with `f` depending only on the components at `S` of integral ideles.
Then for real `s > 1` the function `f x * ψ x * |x| ^ s` is integrable, with integral
`eulerProd (heckeCoeff ψ S) s * μ (Ô^× ∩ V)`, where `|x| = finIdeleAbs x` and
`eulerProd (heckeCoeff ψ S) s` is the partial Euler product `∏_{v ∉ S} (1 - ψ(ϖ_v) q_v^(-s))⁻¹`,
with `ϖ_v` the chosen uniformiser and `q_v` the norm of `v`. -/
lemma integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul (hψ : IsHeckeOfType ψ n)
    (S : Set (FinPlace K)) (f : (𝔸f K)ˣ → ℂ) (V : Set (𝔸f K)ˣ) (μ : Measure (𝔸f K)ˣ)
    [μ.IsHaarMeasure] (hV : IsOpen V) (hV_one : 1 ∈ V)
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_units : ∀ u : (𝔸f K)ˣ, u ∈ idelesUnitOff ∅ → f u * ψ u = if u ∈ V then 1 else 0)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x) :
    ∀ s : ℝ, 1 < s →
      Integrable (fun x : (𝔸f K)ˣ ↦ f x * ψ x * (finIdeleAbs x ^ s : ℝ)) μ ∧
        ∫ x : (𝔸f K)ˣ, f x * ψ x * (finIdeleAbs x ^ s : ℝ) ∂μ =
          eulerProd (heckeCoeff ψ S) s * μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) := by
  -- Split the ideles by their divisor `d x`. The integrand vanishes unless `d x` is an integral
  -- ideal `I`, and on the ideles of divisor `I` it is `χ I * N I ^ (-s)` times a translate of the
  -- indicator of `W = Ô^× ∩ V`. Summing the integrals over `I` gives the Euler product times the
  -- volume of `W`.
  obtain ⟨χ, hχ_zero, hχ_prime, hχ_norm⟩ := hψ.exists_monoidHom_asIdeal_eq_heckeCoeff S
  -- The divisor map `d`: `x` is integral at `w` exactly when the exponent of `w` in `d x` is
  -- nonnegative, the kernel is `Ô^×`, and a uniformiser at `w` goes to the prime `w`.
  obtain ⟨d, hd_count, hd_ker, hd_unif, -⟩ := exists_idele_divisor_hom (K := K)
  have h_integral {x : (𝔸f K)ˣ} {I : Ideal (𝓞 K)} (hx : (d x).val = I) : x.val ∈ Ô K :=
    mem_Ô.mpr fun w ↦ (hd_count x w).mpr (by simp [hx, count_coe_nonneg])
  set W : Set (𝔸f K)ˣ := (idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V with hW
  have hW_vol : μ.real W ≠ 0 := measureReal_idelesUnitOff_empty_inter_ne_zero μ hV hV_one
  intro s hs
  let Z (x : (𝔸f K)ˣ) : ℂ := f x * ψ x * (finIdeleAbs x ^ s : ℝ)
  change Integrable Z μ ∧ ∫ x, Z x ∂μ = eulerProd (heckeCoeff ψ S) s * μ.real W
  -- On an idele of integral divisor, a uniformiser at `w` multiplies `Z` by `χ w * N w ^ (-s)`.
  have h_unif (w : FinPlace K) {x : (𝔸f K)ˣ} {I : Ideal (𝓞 K)} (hx : (d x).val = I) :
      Z (locIdele w (uniformizer w) * x) = χ w.asIdeal * w.q ^ (-s : ℂ) * Z x :=
    mul_finIdeleAbs_rpow_locIdele_uniformizer_mul h_supp h_local hχ_prime s w (h_integral hx)
      (h_integral (I := w.asIdeal * I) (by simp [hd_unif w, hx]))
  -- The part of `Z` of divisor `I`, by induction on the prime factorisation of `I`.
  have h_part (I : Ideal (𝓞 K)) : ∃ t : (𝔸f K)ˣ, ∀ x : (𝔸f K)ˣ,
      (if (d x).val = I then Z x else 0) = χ I * I.absNorm ^ (-s : ℂ) * W.indicator 1 (t * x) := by
    induction I using induction_on_prime with
    | h₁ => simp [hχ_zero]
    | h₂ u hu =>
      -- Divisor `1` means `x` is a unit idele; there `|x| = 1` and `f ψ` is the indicator of `V`.
      refine ⟨1, fun x ↦ ?_⟩
      rw [hu.eq_one]
      have h_div_one : d x = 1 ↔ x ∈ idelesUnitOff ∅ := by rw [← MonoidHom.mem_ker, hd_ker]
      have h_abs_one (hx : x ∈ idelesUnitOff ∅) : finIdeleAbs x = 1 := by
        simp [finIdeleAbs, ideleAbs_eq_prod_of_v_eq_one, mem_idelesUnitOff.mp hx]
      by_cases hx : x ∈ idelesUnitOff ∅
      · -- `↓` applies `map_one` before simp rewrites the ideal `1` as `⊤`.
        simp [Z, h_div_one.mpr hx, h_abs_one hx, h_units x hx, hW, hx, indicator, ↓map_one]
      · simp [h_div_one, hx, hW, indicator]
    | h₃ J p hJ_ne hp ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨w, rfl⟩ : ∃ w : FinPlace K, w.asIdeal = p := ⟨ofPrime hp, rfl⟩
      -- Write a general idele as `u * x` with `u = locIdele w (uniformizer w)`.
      refine ⟨t / locIdele w (uniformizer w), fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := mul_left_surjective (locIdele w (uniformizer w)) y
      have h_coeff : χ (w.asIdeal * J) * ((w.asIdeal * J).absNorm : ℂ) ^ (-s : ℂ) =
          χ w.asIdeal * (w.asIdeal.absNorm : ℂ) ^ (-s : ℂ) * (χ J * J.absNorm ^ (-s : ℂ)) := by
        rw [map_mul, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow, mul_mul_mul_comm]
      -- With `u = locIdele w (uniformizer w)`, the divisor of `u * x` is `w` times that of `x`, and
      -- `(t / u) * (u * x) = t * x`; so `ht` gives the part of divisor `J` on the right, and
      -- `h_unif` compares the two sides.
      rw [map_mul, hd_unif w, ← mul_assoc, div_mul_cancel, h_coeff, mul_assoc, ← ht]
      by_cases hx : (d x).val = J
      · simp [hx, h_unif w hx]
      · simp [ne_bot, hx]
  choose t ht using h_part
  -- Where `f x ≠ 0` the divisor `d x` is an integral ideal, so `Z` is the sum of its parts.
  have h_Z (x : (𝔸f K)ˣ) :
      Z x = ∑' I : Ideal (𝓞 K), χ I * I.absNorm ^ (-s : ℂ) * W.indicator 1 (t I * x) := by
    rw [← tsum_congr fun I ↦ ht I x]
    by_cases hf : f x = 0
    · simp [Z, hf]
    obtain ⟨hx_integral, hx_unit⟩ := h_supp x hf
    obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 K), (d x).val = I :=
      exists_divisor_eq_coeIdeal_of_supp hd_count hx_integral hx_unit
    simp [hI, coeIdeal_inj]
  have h_countable : Countable (Ideal (𝓞 K)) :=
    .of_preimage_singleton fun N ↦ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) N).countable
  -- Integrate term by term; the coefficients `χ I * N I ^ (-s)` sum to the Euler product.
  have h_value : ∫ x, Z x ∂μ = eulerProd (heckeCoeff ψ S) s * μ.real W := by
    simp only [h_Z]
    rw [integral_tsum_mul_indicator_mul_left_of_hasSum μ
      ((isOpen_idelesUnitOff ∅).inter hV).measurableSet hW_vol (hasSum_eulerProd χ hχ_norm hs) t,
      funext hχ_prime]
  -- A function with nonzero integral is integrable, and the Euler product is an exponential.
  refine ⟨.of_integral_ne_zero ?_, h_value⟩
  simp [h_value, hW_vol, eulerProd_eq_exp hψ.norm_heckeCoeff_le hs]

open scoped _root_.Classical in
/-- Tate's zeta integral with the volume. Let `ψ` satisfy `IsHeckeOfType ψ n`, let `μ` be a Haar
measure on the finite ideles, and let `V` be an open set containing `1`. Let `f` satisfy three
conditions: it vanishes unless `x` is integral outside `S` and a unit at the places of `S`;
`f u * ψ u` is the indicator of `V` on the unit ideles `Ô^× = idelesUnitOff ∅`; and its value on
integral ideles depends only on their components at `S`. Then `μ (Ô^× ∩ V) ≠ 0`, and for every real
`s > 1` the function `f x * ψ x * |x| ^ s` is `μ`-integrable with integral
`eulerProd (heckeCoeff ψ S) s * μ (Ô^× ∩ V)`. -/
lemma tate_integral (hψ : IsHeckeOfType ψ n) (S : Set (FinPlace K)) (f : (𝔸f K)ˣ → ℂ)
    (V : Set (𝔸f K)ˣ) (μ : Measure (𝔸f K)ˣ) [μ.IsHaarMeasure] (hV : IsOpen V) (hV_one : 1 ∈ V)
    (h_supp : ∀ x : (𝔸f K)ˣ, f x ≠ 0 →
      (∀ w : FinPlace K, w ∉ S → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ S → v (x.val w) = 1)
    (h_units : ∀ u : (𝔸f K)ˣ, u ∈ idelesUnitOff ∅ → f u * ψ u = if u ∈ V then 1 else 0)
    (h_local : ∀ x y : (𝔸f K)ˣ, x.val ∈ Ô K → y.val ∈ Ô K →
      (∀ w : FinPlace K, w ∈ S → y.val w = x.val w) → f y = f x) :
    μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) ≠ 0 ∧
      ∀ s : ℝ, 1 < s →
        Integrable (fun x : (𝔸f K)ˣ ↦ f x * ψ x * (finIdeleAbs x ^ s : ℝ)) μ ∧
          ∫ x : (𝔸f K)ˣ, f x * ψ x * (finIdeleAbs x ^ s : ℝ) ∂μ =
            eulerProd (heckeCoeff ψ S) s * μ.real ((idelesUnitOff ∅ : Subgroup (𝔸f K)ˣ) ∩ V) :=
  ⟨measureReal_idelesUnitOff_empty_inter_ne_zero μ hV hV_one,
    hψ.integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul S f V μ hV hV_one h_supp h_units h_local⟩

open _root_.NumberField.InfinitePlace _root_.Pi _root_.MeasureTheory.Pi in
/-- The embedding `Φ w : K →+* ℂ` that `PlaceEmbedding K` chooses at the infinite place `w` extends
to a continuous `ℝ`-algebra map `p` on `K ⊗ ℝ = mixedEmbedding.mixedSpace K`:
`p (mixedEmbedding K x) = Φ w x` for `x : K`. -/
lemma exists_continuousAlgHom_mixedEmbedding_eq (w : InfinitePlace K) :
    ∃ p : mixedEmbedding.mixedSpace K →A[ℝ] ℂ, ∀ x : K, p (mixedEmbedding K x) = Φ w x := by
  classical
  -- Take the coordinate at `w`, conjugated if `Φ w` is not `w.embedding`.
  let coord : mixedEmbedding.mixedSpace K →ₐ[ℝ] ℂ :=
    if hw : w.IsReal then ofRealAm.comp ((evalAlgHom _ _ ⟨w, hw⟩).comp (AlgHom.fst ℝ _ _))
    else (evalAlgHom _ _ ⟨w, not_isReal_iff_isComplex.mp hw⟩).comp (AlgHom.snd ℝ _ _)
  have h_coord (x : K) : coord (mixedEmbedding K x) = w.embedding x := by aesop
  let p : mixedEmbedding.mixedSpace K →ₐ[ℝ] ℂ :=
    .comp (if w.embedding = Φ w then AlgHom.id ℝ ℂ else conjAe) coord
  refine ⟨⟨p, p.toLinearMap.continuous_of_finiteDimensional⟩, fun x ↦ ?_⟩
  by_cases h_eq : w.embedding = Φ w
  · simp [p, h_eq, h_coord]
  · -- `w.embedding` is `Φ w` or its conjugate, since `Φ w` induces the place `w`.
    have h_conj : w.embedding = ComplexEmbedding.conjugate (Φ w) := by
      simpa [mk_Φ, h_eq] using embedding_mk_eq (Φ w)
    simp only [p, ite_eq_right h_eq]
    simp [h_coord, h_conj]

open _root_.Units _root_.NumberField.Units in
/-- Let `ψ` satisfy `IsHeckeOfType ψ n`. There is a finite idele `d`, a level of `ψ`, such that
every idele `y` with `d * (y - 1) ∈ Ô K` is integral (`Ô K`: the finite adeles that are integral
everywhere) and, if `y` is a unit idele (`y ∈ idelesUnitOff ∅`), satisfies `ψ y = 1`. -/
lemma exists_level (hψ : IsHeckeOfType ψ n) :
    ∃ d : (𝔸f K)ˣ, ∀ y : (𝔸f K)ˣ, d * (y.val - 1) ∈ Ô K →
      y.val ∈ Ô K ∧ (y ∈ idelesUnitOff ∅ → ψ y = 1) := by
  -- The unit ideles outside the open kernel of `ψ` form a compact set that misses `1`, so its
  -- complement in `Ô` contains `1 + M Ô` for some integer `M ≠ 0`.
  let U : Set (𝔸f K) :=
    SetLike.coe (Ô K) \ val '' (SetLike.coe (idelesUnitOff ∅) \ (ψ.ker : Set (𝔸f K)ˣ))
  have h_closed : IsClosed (val '' (SetLike.coe (idelesUnitOff ∅) \ (ψ.ker : Set (𝔸f K)ˣ))) :=
    ((isCompact_idelesUnitOff_empty.diff hψ.isOpen_ker).image continuous_val).isClosed
  have hU : U ∈ nhds 1 := (isOpen_Ô.sdiff h_closed).mem_nhds (by simp)
  obtain ⟨M, hM, h_nhds⟩ : ∃ M : ℕ, M ≠ 0 ∧ ∀ x ∈ Ô K, M * x + 1 ∈ U :=
    mem_nhds_zero_finAdele_iff.mp ((map_add_right_nhds_zero 1).le hU)
  let d : (𝔸f K)ˣ := (isUnit_natCast_finAdele (E := K) hM).unit⁻¹
  refine ⟨d, fun y hy ↦ ?_⟩
  -- With `d = M⁻¹`, the point `M * (d * (y - 1)) + 1` of `U` is `y` itself.
  have h_mem : y.val ∈ U := by simpa [d, ← mul_assoc] using h_nhds (d * (y.val - 1)) hy
  simpa [U, val_inj] using h_mem

open _root_.NumberField.InfinitePlace _root_.Units _root_.NumberField.Units _root_.Real _root_.GRHReadable.New.ZetaIntegral _root_.Module _root_.DFunLike in
/-- Let `ψ ≠ 1` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`): its
kernel is open, and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` for `x ∈ Kˣ`. Then `ψ` extends to a
homomorphism `X` to `ℂ` from the idele group `(K ⊗ ℝ)ˣ × (𝔸f K)ˣ` with four properties. `X` is
trivial on the principal ideles `principalIdeles K` (the diagonal image of `Kˣ`),
`X (t, a) = X (t, 1) * ψ a`, `X` is continuous in the infinite component, and `X c ≠ 1` for some
idele `c` with `ideleModule c = 1`. -/
lemma exists_idele_character (hψ : IsHeckeOfType ψ n) (hψ_ne : ψ ≠ 1) :
    ∃ X : (mixedEmbedding.mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ,
      (∀ γ : principalIdeles K, X γ = 1) ∧
      (∀ (t : (mixedEmbedding.mixedSpace K)ˣ) (a : (𝔸f K)ˣ), X (t, a) = X (t, 1) * ψ a) ∧
      Continuous (fun t : (mixedEmbedding.mixedSpace K)ˣ ↦ X (t, 1)) ∧
      ∃ c : (mixedEmbedding.mixedSpace K)ˣ × (𝔸f K)ˣ, ideleModule c = 1 ∧ X c ≠ 1 := by
  -- Take `X (t, a) = ∏ w, (p w t / ‖p w t‖) ^ n w * ψ a`, with `p w` the extension of `Φ w`.
  choose p hp using exists_continuousAlgHom_mixedEmbedding_eq (K := K)
  -- The homomorphism `arg` is `z ↦ z / ‖z‖`.
  let arg : ℂˣ →* ℂˣ := .id ℂˣ / map (ofRealHom.toMonoidHom.comp normHom.toMonoidHom)
  have h_arg (z : ℂˣ) : (arg z : ℂ) = z / ‖z.val‖ := by simp [arg]
  let X : (mixedEmbedding.mixedSpace K)ˣ × (𝔸f K)ˣ →* ℂ := (coeHom ℂ).comp <|
    .coprod (∏ w, (arg.comp (map (p w).toAlgHom.toRingHom.toMonoidHom)) ^ n w) ψ
  have hX_apply (t : (mixedEmbedding.mixedSpace K)ˣ) (a : (𝔸f K)ˣ) :
      X (t, a) = (∏ w : InfinitePlace K, (p w t.val / (‖p w t.val‖ : ℂ)) ^ n w) * ψ a := by
    simp [X, h_arg]
  refine ⟨X, ?_, fun t a ↦ by simp [hX_apply], ?_, ?_⟩
  · -- On the principal idele of `x`, `X` is the left side of the defining identity of `ψ`.
    rintro ⟨_, x, rfl⟩
    simpa [hX_apply, hp, mul_comm] using hψ.apply_principalIdele_mul_prod_eq_one x
  · -- At infinity `X` is a product of powers of the continuous maps `t ↦ p w t / ‖p w t‖`.
    simp only [hX_apply]
    -- `↓` applies `IsUnit.map` to `p w t` before simp unfolds the unit `t`.
    fun_prop (disch := simp [IsUnit.ne_zero, ↓IsUnit.map])
  · -- Take `a` with `ψ a ≠ 1` and rescale it to module one by a positive real at infinity.
    obtain ⟨a, ha⟩ : ∃ a : (𝔸f K)ˣ, ψ a ≠ 1 := exists_ne hψ_ne
    have h_pos : 0 < ideleModule (1, a⁻¹) ^ (finrank ℚ K : ℝ)⁻¹ :=
      rpow_pos_of_pos (ideleModule_pos _) _
    refine ⟨(map (algebraMap ℝ _).toMonoidHom (mk0 _ h_pos.ne'), a), ?_, ?_⟩
    · -- The norm of the real number `r` at infinity is `r ^ [K : ℚ] = |a|⁻¹`, so the module is one.
      -- `↓` uses `mixedEmbedding.finrank` before simp splits the dimension over the real and
      -- complex places.
      simp [ideleModule, finIdeleAbs, ↓mixedEmbedding.finrank, rpow_inv_natCast_pow,
        finrank_pos.ne', abs_of_nonneg, -Prod.algebraMap_apply]
    · -- A positive real number at infinity does not change `X`, so `X (r, a) = ψ a`.
      simpa [X, arg, abs_of_pos h_pos, h_pos.ne', -Prod.algebraMap_apply] using ha

open scoped _root_.Classical in
omit [PlaceEmbedding K] in
open _root_.Units _root_.NumberField.Units _root_.Real _root_.GRHReadable.New.ZetaIntegral in
/-- The zeta integral at infinity. Let `χ` be a continuous function on the units of `K ⊗ ℝ` (the
mixed space) with `χ 1 = 1`, and integrate `χ t * |t| ^ s` against the tent `max (ρ - dist t 1) 0`,
where `|t| = ideleModule (t, 1)` is the absolute value of the norm of `t`. There is `0 < r < 1` such
that for every `ρ ≤ r` the integrand is integrable for all real `s`, and for `0 < ρ ≤ r` the
integral does not vanish at `s = 1`. -/
lemma exists_radius_tent_integral_ne_zero {χ : (mixedEmbedding.mixedSpace K)ˣ → ℂ}
    (hχ_cont : Continuous χ) (hχ_one : χ 1 = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ρ ≤ r,
      (∀ s : ℝ, Integrable (fun t : (mixedEmbedding.mixedSpace K)ˣ ↦
        max (ρ - dist t.val 1) 0 * χ t * (ideleModule (t, 1) ^ s : ℝ)) .haar) ∧
      (0 < ρ → ∫ t : (mixedEmbedding.mixedSpace K)ˣ,
        max (ρ - dist t.val 1) 0 * χ t * (ideleModule (t, 1) ^ (1 : ℝ) : ℝ) ∂.haar ≠ 0) := by
  let A (ρ s : ℝ) (t : (mixedEmbedding.mixedSpace K)ˣ) : ℂ :=
    max (ρ - dist t.val 1) 0 * χ t * (ideleModule (t, 1) ^ s : ℝ)
  have hA_cont (ρ s : ℝ) : Continuous (A ρ s) := by fun_prop (disch := simp [ne_of_gt])
  -- On a closed ball of radius `r` at `1` all points are units and `χ` has positive real part.
  have h_nhds : val '' (χ ⁻¹' {z : ℂ | 0 < z.re}) ∈ nhds (1 : mixedEmbedding.mixedSpace K) :=
    isOpenMap_val.image_mem_nhds
      (hχ_cont.tendsto 1 ((isOpen_re_gt 0).mem_nhds (by simp [hχ_one])))
  obtain ⟨r, hr, h_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h_nhds
  -- As `0` is not a unit, it is not in the ball, so `r < 1`.
  have hr_one : r < 1 := by
    by_contra! h_le
    obtain ⟨u, -, hu⟩ := h_ball (a := 0) (by simpa using h_le)
    exact u.ne_zero hu
  refine ⟨r, hr, hr_one, fun ρ hρ ↦ ?_⟩
  -- The tent of radius `ρ` is supported in the ball, which is compact in the units.
  have h_compact : IsCompact (val ⁻¹' Metric.closedBall (1 : mixedEmbedding.mixedSpace K) r) :=
    isOpenEmbedding_val.isCompact_preimage' (isCompact_closedBall 1 r)
      (h_ball.trans (Set.image_subset_range _ _))
  have hA_int (s : ℝ) : Integrable (A ρ s) .haar := by
    refine (hA_cont ρ s).integrable_of_hasCompactSupport (.intro h_compact fun t ht ↦ ?_)
    have h_le : ρ ≤ dist t.val 1 := hρ.trans (not_le.mp ht).le
    simp [A, h_le]
  refine ⟨hA_int, fun hρ_pos ↦ ?_⟩
  -- The real part of the integrand is nonnegative, and positive at `1`.
  have h_nonneg (t : (mixedEmbedding.mixedSpace K)ˣ) : 0 ≤ (A ρ 1 t).re := by
    by_cases! ht : ρ ≤ dist t.val 1
    · simp [A, ht]
    have hχ_pos : 0 < (χ t).re := by simpa [val_inj] using h_ball (ht.le.trans hρ)
    calc 0 ≤ max (ρ - dist t.val 1) 0 * (χ t).re * ideleModule (t, 1) := by
          positivity [ideleModule_pos (t, 1)]
      _ = (A ρ 1 t).re := by simp [A]
  have h_pos : 0 < ∫ t, (A ρ 1 t).re ∂.haar :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) (hA_int 1).re h_nonneg
      (by simpa [A, hχ_one, Prod.mk_one_one, hρ_pos.le] using hρ_pos.ne')
  exact ne_zero_of_re_pos (h_pos.trans_eq (integral_re (hA_int 1)))

open _root_.NumberField.mixedEmbedding (mixedSpace)

/-- Let `v` be a valuation and `a`, `x` elements with `1 < v a` and `v a * v (x - 1) ≤ 1`. Then
`v x = 1`, because the second hypothesis forces `v (x - 1) < 1`. -/
theorem _root_.GRHReadable.Valuation.map_eq_one_of_one_lt_of_mul_map_sub_one_le {R Γ₀ : Type*}
    [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {a x : R} (ha : 1 < v a)
    (h_mul : v a * v (x - 1) ≤ 1) : v x = 1 := by
  have h_sub : v (x - 1) < v 1 := by
    rw [map_one]
    by_contra! h_ge
    exact (ha.trans_le (le_mul_of_one_le_right' h_ge)).not_ge h_mul
  rw [← sub_add_cancel x 1, v.map_add_eq_of_lt_right h_sub, map_one]

/-- Let `v` be a valuation and `a`, `x` elements with `v a ≤ 1` and `v x ≤ 1`. Then
`v a * v (x - 1) ≤ 1`. -/
theorem _root_.GRHReadable.Valuation.mul_map_sub_one_le_one_of_map_le_one {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {a x : R} (ha : v a ≤ 1)
    (hx : v x ≤ 1) : v a * v (x - 1) ≤ 1 :=
  mul_le_one' ha (v.map_sub_le hx (map_one v).le)

open _root_.GRHReadable.Valuation _root_.Valuation _root_.GRHReadable.New.ZetaIntegral in
/-- The zeta integral at the finite places. Let `ψ` be the finite part of a Hecke character of type
`n` (`IsHeckeOfType ψ n`). There are a level `d`, a finite set `T` of finite places and a constant
`κ ≠ 0` such that, for real `s > 1`, the function `ψ x * |x| ^ s` times the indicator
`adelicTent 1 d (1, x)` of `1 + d⁻¹ Ô` is integrable on the finite ideles, and its integral is `κ`
times the Euler product `eulerProd (heckeCoeff ψ T) s` over the places outside `T`. Here
`|x| = finIdeleAbs x` is the module of `x`. -/
lemma exists_level_tate_integral (h : IsHeckeOfType ψ n) :
    ∃ (d : (𝔸f K)ˣ) (T : Finset (FinPlace K)) (κ : ℂ), κ ≠ 0 ∧ ∀ s : ℝ, 1 < s →
      Integrable (fun x : (𝔸f K)ˣ ↦
        (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ)) .haar ∧
      ∫ x : (𝔸f K)ˣ, (adelicTent 1 d (1, x.val) : ℂ) * ψ x * (finIdeleAbs x ^ s : ℝ) ∂.haar =
        eulerProd (heckeCoeff ψ T) s * κ := by
  classical
  -- Elements of `1 + d⁻¹ Ô` are integral, and `ψ = 1` on the units among them. Apply
  -- `tate_integral` with `T` the places where `d` is not integral.
  obtain ⟨d, h_level⟩ := h.exists_level
  have h_fin : {w : FinPlace K | ¬v (d.val w) ≤ 1}.Finite :=
    Filter.eventually_cofinite.mp (d.val.property.mono fun w hw ↦
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).mp hw)
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinPlace K), ∀ w : FinPlace K, w ∈ T ↔ ¬v (d.val w) ≤ 1 :=
    h_fin.exists_finset
  let f (x : (𝔸f K)ˣ) : ℂ := adelicTent 1 d (1, x.val)
  have h_mem (x : 𝔸f K) : d.val * (x - 1) ∈ Ô K ↔ ∀ w, v (d.val w) * v (x w - 1) ≤ 1 := by
    simp only [mem_Ô, finAdele_mul_apply, finAdele_sub_apply, finAdele_one_apply, map_mul]
  have h_supp (x : (𝔸f K)ˣ) (hx : f x ≠ 0) :
      (∀ w : FinPlace K, w ∉ T → v (x.val w) ≤ 1) ∧ ∀ w : FinPlace K, w ∈ T → v (x.val w) = 1 := by
    have hx_mem : d.val * (x.val - 1) ∈ Ô K := by
      by_contra hx_not
      simp [f, hx_not] at hx
    refine ⟨fun w _ ↦ mem_Ô.mp (h_level x hx_mem).1 w, fun w hw ↦ ?_⟩
    -- At `w ∈ T`, `1 < v (d w)` and `v (d w) * v (x w - 1) ≤ 1` give `v (x w) = 1`.
    have hd : 1 < v (d.val w) := not_le.mp ((hT w).mp hw)
    exact Valuation.map_eq_one_of_one_lt_of_mul_map_sub_one_le Valued.v hd
      ((h_mem x).mp hx_mem w)
  -- On a unit `u` with `d (u - 1) ∈ Ô` the tent is `1` and `ψ u = 1` (`h_level`); else it is `0`.
  have h_units : ∀ u : (𝔸f K)ˣ, u ∈ idelesUnitOff ∅ →
      f u * ψ u = if u ∈ {y : (𝔸f K)ˣ | d * (y.val - 1) ∈ Ô K} then 1 else 0 := by
    simp +contextual [f, h_level, apply_ite ofReal]
  have h_local (x y : (𝔸f K)ˣ) (hx : x.val ∈ Ô K) (hy : y.val ∈ Ô K)
      (h_eq : ∀ w : FinPlace K, w ∈ T → y.val w = x.val w) : f y = f x := by
    -- Outside `T` the condition `v (d w) * v (x w - 1) ≤ 1` holds for every integral `x`.
    have h_off {z : 𝔸f K} (hz : z ∈ Ô K) {w : FinPlace K} (hw : w ∉ T) :
        v (d.val w) * v (z w - 1) ≤ 1 :=
      Valued.v.mul_map_sub_one_le_one_of_map_le_one (by simpa [hT] using hw) (mem_Ô.mp hz w)
    have h_cond : d.val * (y.val - 1) ∈ Ô K ↔ d.val * (x.val - 1) ∈ Ô K := by
      rw [h_mem, h_mem]
      refine forall_congr' fun w ↦ ?_
      by_cases hw : w ∈ T
      · rw [h_eq w hw]
      · exact iff_of_true (h_off hy hw) (h_off hx hw)
    simp [f, h_cond]
  -- `κ` is the volume of the unit ideles in `1 + d⁻¹ Ô`.
  obtain ⟨h_vol, h_tate⟩ := h.tate_integral T f {y | d * (y.val - 1) ∈ Ô K} .haar
    isOpen_Ô.preimage_of_continuous (by simp) h_supp h_units h_local
  exact ⟨d, T, _, ofReal_ne_zero.mpr h_vol, h_tate⟩

/-- Comparison through a common approximation. Suppose that for every `l > 0` some number `i` is
within `C * l ^ δ * |φ b|` of `θ b` for all `b` with `N b = l`. If `0 < N a` and `N b = N a`, then
`|θ a - θ b| ≤ C * N a ^ δ * (|φ a| + |φ b|)`. -/
theorem _root_.GRHReadable.abs_sub_le_mul_rpow_of_forall_exists_abs_sub_le {G : Type*}
    {N θ φ : G → ℝ} {C δ : ℝ}
    (h_approx : ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : G, N b = l → |i - θ b| ≤ C * l ^ δ * |φ b|)
    {a b : G} (ha_pos : 0 < N a) (h_eq : N b = N a) :
    |θ a - θ b| ≤ C * N a ^ δ * (|φ a| + |φ b|) := by
  obtain ⟨i, hi⟩ := h_approx (N a) ha_pos
  calc |θ a - θ b| ≤ |i - θ a| + |i - θ b| := by
        rw [abs_sub_comm i (θ a)]
        exact abs_sub_le (θ a) i (θ b)
    _ ≤ C * N a ^ δ * |φ a| + C * N a ^ δ * |φ b| := add_le_add (hi a rfl) (hi b h_eq)
    _ = C * N a ^ δ * (|φ a| + |φ b|) := by ring

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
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

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

namespace FloorGroups

variable [TraceOne A] {T : 𝔰.Form A} (a : Fin 𝔰.ϱ)
  {g s : T.G} [H : IsHermitianUnit T.splitGram]
  (p q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A)

/-! ### The Heisenberg groups of the floors and the Bessel subgroup -/

/-- The isometry ν(v, β) of floor a: the Eichler transformation with
e*_a ↦ e*_a + v + (β − τh(v,v))e_a, for β skew. Here v is a vector of the floors at least a + 1,
extended by zero. -/
def _root_.GRHReadable.New.Floors.TraceOne.heisenbergElem : U T.splitGram :=
  let v := inclMatrix A (↑) *ᵥ p.1
  U.of H.2
      (eichlerMap T.splitGram (Pi.single (inl a) 1) (-v)
        (element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2)) <| by
    -- The Eichler map is unitary: `e_a` is isotropic and orthogonal to `v`, and the parameter has
    -- trace `h(v, v)` because `τ + star τ = 1` and `p.2` is skew.
    have h_trace : element * star v ⬝ᵥ T.splitGram *ᵥ v - p.2 +
        star (element * star v ⬝ᵥ T.splitGram *ᵥ v - (p.2 : A)) =
          star (-v) ⬝ᵥ T.splitGram *ᵥ (-v) := by
      simp [IsHermitianUnit.conjTranspose_eq, ↓ star_dotProduct_mulVec_comm, mulVec_neg]
      grind
    obtain ⟨e, he⟩ :=
      exists_unitary_eq_eichlerMap (x := Pi.single (inl a) 1) H.conjTranspose_eq (by simp)
        (by simp [v, inclMatrix_val_mulVec]) h_trace
    rw [← he]
    exact e.2

/-- The Heisenberg element ν(v, β) sends w to w + w(e*_a)v + ((β − τh(v, v))w(e*_a) − h(v, w))e_a.
Here w(e*_a) is the e*_a coordinate of w, and v is the vector of floors at least a + 1, extended by
zero. -/
@[local simp ↓]
lemma heisenbergElem_mulVec (w : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex → A) :
    let v := inclMatrix A (↑) *ᵥ p.1
    heisenbergElem (T := T) a p *ᵥ w =
      w + w (eStar a) • v +
        ((p.2 - element * star v ⬝ᵥ T.splitGram *ᵥ v) * w (eStar a) - star v ⬝ᵥ T.splitGram *ᵥ w) •
          Pi.single (inl a) 1 := by
  have h_coe : (heisenbergElem (T := T) a p).val.val =
      eichlerMap T.splitGram (Pi.single (inl a) 1) (-(inclMatrix A (↑) *ᵥ p.1))
        (element * star (inclMatrix A (↑) *ᵥ p.1) ⬝ᵥ T.splitGram *ᵥ inclMatrix A (↑) *ᵥ p.1 -
          p.2) := rfl
  have h_pair : star (Pi.single (inl a) (1 : A)) ⬝ᵥ T.splitGram *ᵥ w = w (eStar a) := by simp
  rw [h_coe, eichlerMap_mulVec, h_pair]
  simp only [star_neg, neg_dotProduct]
  module

end FloorGroups

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m}
  (b : Fin 𝔰.n)
  [MeasurableSpace Z]
  {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-- The measure `η_l` on the unitary group. For `l < ϱ` it is the image of the Haar measure of
`V_(l+1)` times the skew measure of the place, under the Heisenberg parametrisation
`New.Floors.TraceOne.heisenbergElem` of `N_l`. Otherwise it is the unit mass at `1`. -/
def Place.heisenbergMeasure [H : IsHermitianUnit T.splitGram] (l : ℕ) : Measure (U T.splitGram) :=
  if h : l < 𝔰.ϱ then (volume.prod P.skewMeasure).map (heisenbergElem (T := T) ⟨l, h⟩) else dirac 1

@[simp]
lemma heisenbergMeasure_eq_dirac_one [H : IsHermitianUnit T.splitGram]
    (h : 𝔰.ϱ ≤ l) : heisenbergMeasure l = dirac (1 : T.G) :=
  dite_eq_right h.not_gt

@[fun_prop]
lemma continuous_orbitPoint : Continuous (orbitPoint b : T.G → 𝔰.BesselIndex → A) := by
  fun_prop [orbitPoint]

/-- The unitary group is closed in the space of matrices, with the subspace topology. -/
lemma isClosedEmbedding_unitary_coe [H : IsHermitianUnit T.splitGram] :
    Topology.IsClosedEmbedding fun g : T.G ↦ (g : GL 𝔰.BesselIndex A).val :=
  isClosedEmbedding_coe H.2

/-- A function with values in the unitary group is measurable if it is measurable as a function
with values in matrices. -/
lemma measurable_unitary_of_coe [H : IsHermitianUnit T.splitGram] {f : Z → T.G}
    (hf : Measurable fun z : Z ↦ (f z : GL 𝔰.BesselIndex A).val) : Measurable f :=
  isClosedEmbedding_unitary_coe.measurableEmbedding.measurable_comp_iff.1 hf

@[fun_prop]
lemma continuous_weylElem [H : IsHermitianUnit T.splitGram] :
    Continuous (weylElem 𝔰.ϱ : (ℕ → Aˣ) → T.G) := by
  refine isClosedEmbedding_unitary_coe.continuous_iff.2 (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, weylElem, weylOn, Units.isUnit, and_true, and_self,
    ↓inverse_star_unit, Pi.star_apply, isUnit_star, star_star, Ring.inverse_invertible, invOf_units,
    of_apply]
  -- each entry is constant, a parameter, or its conjugate inverse
  split_ifs <;> fun_prop

@[fun_prop]
lemma measurable_floorWeyl [H : IsHermitianUnit T.splitGram] :
    Measurable (floorWeyl l : A → T.G) := by
  classical
  have h_isUnit : Measurable fun c : A ↦ IsUnit c :=
    measurableEmbedding_units_val.measurableSet_range.mem
  refine measurable_unitary_of_coe
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_)
  simp only [floorWeyl, weylOn, eq_ite_iff, not_and, Pi.star_apply, isUnit_star, star_star,
    of_apply]
  -- each entry is constant, `c`, or its conjugate inverse, on pieces cut out by `IsUnit c`
  apply_rules [Measurable.ite] <;> measurability

@[fun_prop]
lemma continuous_heisenbergElem [H : IsHermitianUnit T.splitGram]
    {a : Fin 𝔰.ϱ} : Continuous (heisenbergElem (T := T) a) := by
  refine isClosedEmbedding_unitary_coe.continuous_iff.2 ?_
  simp only [↓comp_def, heisenbergElem, eichlerMap, star_neg, mulVec_mulVec, Pi.star_single,
    star_one, single_vecMul, one_smul, val_of_coe]
  fun_prop

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real unitary group G₁, unipotent coordinates and Bessel functions

The form `(𝔰.middleGram N).splitGram` on the space Y₀ of column vectors indexed by `𝔰.BesselIndex`
is the sum of ϱ hyperbolic planes, the identity form on X₀ = A^κ and a line of norm −N. Its
archimedean version is the complex form `New.Shape.J₁`, whose space has basis `e_a`, `x_i`, `z`,
`e*_a` with `h(z, z) = -1` for the hermitian form `h`, and frame `e_0, …, e_{ϱ-1}, z`. The file
embeds the unitary group of X₀ in U(Y₀) and in `G₁`. It gives explicit elements of the unipotent
groups 𝖴⁰ = `New.Shape.Form.besselU0` and 𝖴 = `New.Shape.Form.besselU`, and measures on them. It
then defines Bessel functions on `G₁`.

## Main definitions and results

* `New.exists_besselU_mul_toBesselH`: for N a unit, a coefficient ring with an element of trace one
  and an invertible hermitian form, every element of `besselS` is a product `u h` with `u` in
  `besselU` and `h` in the image of `New.toBesselH`.
* `New.Shape.G₁`, `New.Shape.J₁`: the group and its form.
* `New.RealPlace.unipotentOf`, `New.RealPlace.mem_besselU0_iff_unipotentOf`: a parametrization of
  the unipotent group `New.Shape.Form.besselU0` that fixes the frame.
* `New.RealPlace.embedH`: the unitary group of the `x_i` inside `G₁`.
* `New.Shape.besselHaar₀`, `New.Shape.besselHaar`: measures on 𝖴⁰ and 𝖴, pushed forward from
  Lebesgue measure on the parameters and, for 𝖴, from its product with the measure on 𝖴⁰.
* `New.IsBesselFunction`: bounded measurable functions that transform by a character under the
  unipotent group `New.Shape.Form.besselU` and by `rep` under `U(κ)`.

Notions from other files:
* `New.Shape.Form.splitGram T`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T. Identity blocks pair the first and last ϱ indices, T is the middle block, and all other
  entries are zero.
* `New.inclMatrix`: for a map u : m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.frameMatrix`: the square submatrix on the rows and columns of the frame.
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by the unipotent group 𝖴 =
  `New.Shape.Form.besselU` and the fixer H = `New.Shape.Form.besselH` of the basis vectors that
  are not indexed by κ.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`
and `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

namespace New

variable {A : Type _} [CommRing A] [StarRing A] {𝔰 : Shape} {N : A}

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

/-- The embedding of the unitary group of the identity form on X₀ = A^κ into the unitary group
`(𝔰.middleGram N).G`, acting on X₀ and fixing the other basis vectors. -/
@[local simp, simps! -isSimp apply_coe_val]
noncomputable def toBesselH (𝔰 : Shape) (N : A) : U (1 : Matrix 𝔰.κ 𝔰.κ A) →* (𝔰.middleGram N).G :=
  ((Units.map
        { toFun m := fromBlocks 1 0 0 ((m.fromBlocks 0 0 1).fromBlocks 0 0 1)
          map_one' := by simp
          map_mul' := by simp [fromBlocks_multiply] }).comp
      (U 1).subtype).codRestrict (𝔰.middleGram N).G
    -- `↓` unfolds membership in the unitary group before the group itself is simplified.
    (by simp [↓mem_U, middleGram, fromBlocks_conjTranspose, splitGram, fromBlocks_multiply,
      fromBlocks_mul_fromRows, fromCols_mul_fromBlocks])

@[simp]
lemma toBesselH_mem (u : U (1 : Matrix 𝔰.κ 𝔰.κ A)) : toBesselH 𝔰 N u ∈ besselH := by
  -- In the columns not indexed by κ the block matrix agrees with the identity.
  refine mem_floorGroup.2 ?_
  rintro i (b | (k | ⟨⟩) | b) h_floor
  case inr.inl.inl => simp at h_floor
  all_goals rcases i with a | (l | ⟨⟩) | a <;> simp [Matrix.one_apply]

end New

/-!
## The real group G₁, frame and column matrices, free-entry coordinates

Definitions for the archimedean group `New.Shape.G₁`, the unitary group of the complex form
`New.Shape.J₁`. Its basis is `e_a`, `x_i`, `z`, `e*_a`, indexed by `New.Shape.BesselIndex`, also
written `SplitIndex 𝔰.ϱ 𝔰.MiddleIndex` or `Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ`, as `inl a`,
`inr (inl (inl i))`, `inr (inl (inr ()))`, `inr (inr a)`. The frame `New.Shape.besselFrame` is
`(f_0, …, f_ϱ) = (e_0, …, e_{ϱ-1}, z)`.
-/

section RealFrame

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New.Shape

variable (𝔰 : Shape)

/-! ### The group -/

/-- The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the standard
positive form on κ, and one vector z with h(z, z) = −1. -/
abbrev G₁ : Subgroup (GL 𝔰.BesselIndex ℂ) := (𝔰.middleGram (1 : ℂ)).G

/-- The space of (ϱ+1)×(ϱ+1) complex matrices. -/
abbrev FrameMatrix : Type := Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ

/-! ### The form, the column matrices of the basis vectors, parameters of unipotents -/

/-- The Gram matrix of the hermitian form defining G₁: ϱ hyperbolic pairs e_a, e*_a, the
identity on X₀, and h(z, z) = −1. -/
abbrev J₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram

/-- The matrix with ϱ columns, the basis vectors e_0, …, e_{ϱ-1}. -/
abbrev isotropicCols : Matrix (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex)

/-- The matrix whose columns, indexed by κ, are the basis vectors x_i of X₀. -/
abbrev definiteCols : Matrix 𝔰.BesselIndex 𝔰.κ ℂ := inclMatrix ℂ 𝔰.indexX₀

/-- The matrix with ϱ columns, the basis vectors e*_0, …, e*_{ϱ-1}. -/
abbrev dualCols : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (Fin 𝔰.ϱ) ℂ :=
  inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex)

/-- The one-column matrix whose column is the basis vector z. -/
abbrev zCol : Matrix 𝔰.BesselIndex Unit ℂ := inclMatrix ℂ fun _ : Unit ↦ 𝔰.z

/-- The space of pairs consisting of a complex ϱ×κ matrix and a real ϱ×ϱ matrix. -/
abbrev UnipotentParams : Type := Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ

end New.Shape namespace New

variable {j : ℕ} {𝔰 : Shape}

/-- For y in G₁, the a-th vector y⁻¹f_a of the frame moved by y⁻¹, as a vector of the standard
Euclidean space. -/
def frameVector (y : 𝔰.G₁) (a : Fin (𝔰.ϱ + 1)) : EuclideanSpace ℂ 𝔰.BesselIndex :=
  WithLp.toLp 2 fun i : 𝔰.BesselIndex ↦ y⁻¹.1 i (𝔰.besselFrame a)

/-- For y∈G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of the frame with
its translate. -/
abbrev realFrameGram (y : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ :=
  (𝔰.middleGram 1).frameGram y.val.val

namespace RealPlace

/-- Coordinates on matrices, as a continuous `ℝ`-linear map. For a set `p` of positions `(a, i)`,
a matrix `M` goes to its complex entries in row `e_a` and column `i` for `(a, i)` in `p`,
together with the imaginary parts of its entries in row `e_a` and column `e*_a`. -/
@[simps apply_fst apply_snd]
def freeEntries (p : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ →L[ℝ] (Subtype p → ℂ) × (Fin 𝔰.ϱ → ℝ) where
  toFun M := (fun x : Subtype p ↦ M (Sum.inl x.val.1) x.val.2,
    fun a : Fin 𝔰.ϱ ↦ (M (Sum.inl a) (eStar a)).im)
  map_add' := by simp [funext_iff]
  map_smul' := by simp [funext_iff]

/-- The positions (a, i), meaning row `e_a` and column i, of the complex coordinates of the
frame-fixing unipotent group. The predicate is false for the columns `e_b` and `z` of the frame. It
is true for the columns indexed by `κ`. For the column `e*_b` it says `a < b`. It differs from
`New.RealPlace.IsFreeEntry` by leaving out the columns of the frame. -/
@[simp]
def IsFreeEntry₀ (x : Fin 𝔰.ϱ × 𝔰.BesselIndex) : Prop :=
  (∃ i : 𝔰.κ, x.2 = 𝔰.indexX₀ i) ∨ ∃ b > x.1, x.2 = eStar b

/-- The positions (a, i) with row e_a and column e_b or e*_b for b > a, or any column of the middle
block. -/
def IsFreeEntry : Fin 𝔰.ϱ × 𝔰.BesselIndex → Prop
  | (a, Sum.inl b) | (a, eStar b) => a < b
  | (_, Sum.inr (Sum.inl _)) => True

attribute [simp] IsFreeEntry.eq_1 IsFreeEntry.eq_2 IsFreeEntry.eq_3

/-! ### Upper unitriangular matrices, and properties of `J₁` -/

/-- The space of complex families indexed by the pairs a < b among j indices: the entries of a
j×j matrix strictly above the diagonal. -/
abbrev UpperEntries (j : ℕ) : Type := {p : Fin j × Fin j // p.1 < p.2} → ℂ

/-- The upper unitriangular j×j complex matrix whose entries above the diagonal are the given
family x. -/
def unitriangularMatrix (x : UpperEntries j) : Matrix (Fin j) (Fin j) ℂ :=
  of fun a b : Fin j ↦ if h : a < b then x ⟨(a, b), h⟩ else if a = b then 1 else 0

@[fun_prop]
lemma continuous_unitriangularMatrix :
    Continuous (unitriangularMatrix : UpperEntries j → Matrix (Fin j) (Fin j) ℂ) := by
  unfold unitriangularMatrix
  continuity

/-- The Gram matrix `New.Shape.J₁` is a hermitian involution. -/
instance isHermitianInvolution_J₁ : IsHermitianInvolution 𝔰.J₁ where
  isHermitian := ext <| by simp [eq_comm, splitGram, middleGram, Matrix.one_apply]
  mul_self := ext <| by simp [eq_comm, splitGram, middleGram, mul_apply, Matrix.one_apply]

/-- The Gram matrix `New.Shape.J₁` is hermitian and invertible. -/
instance instIsHermitianUnitComplexBesselIndexJ₁ : Floors.IsHermitianUnit 𝔰.J₁ where
  conjTranspose_eq := IsHermitianInvolution.isHermitian
  isUnit := IsHermitianInvolution.isUnit

end RealPlace

end New

end RealFrame

/-!
## Explicit elements of 𝖴⁰, H and 𝖴 in G₁

Explicit matrices for subgroups of the unitary group `New.Shape.G₁` of the form `New.Shape.J₁`, with
basis `e_a`, `x_i`, `z`, `e*_a`.

* `New.RealPlace.liftUnitriangular`: an element of `New.Shape.Form.besselU` with a given
  unitriangular block on the frame.
-/

section UnipotentCoords

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape} {l m n o : Type} [Fintype n] [DecidableEq n]
  {e : m → n} {e' : l → n} {M : Matrix m o ℂ}

/-! ### Matrices of basis columns -/

/-- Two families of basis columns with no common index are orthogonal. -/
theorem inclMatrix_gram_eq_zero (h_ne : ∀ (i : l) (j : m), e' i ≠ e j) :
    (inclMatrix ℂ e')ᴴ * inclMatrix ℂ e = 0 := by
  aesop (add simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply])

/-- The basis columns selected by an injective map are orthonormal. -/
lemma inclMatrix_gram_eq_one [DecidableEq m] (h_inj : ∀ i j : m, e i = e j → i = j) :
    (inclMatrix ℂ e)ᴴ * inclMatrix ℂ e = 1 := by
  aesop (add simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply])

variable [Fintype m]

omit [DecidableEq n] in
/-- A known product `A * B = C` can be rewritten inside the right-associated product
`A * (B * M)`. -/
theorem mul_mul_eq_of_mul_eq {A : Matrix l n ℂ} {B : Matrix n m ℂ} {C : Matrix l m ℂ}
    (h_mul : A * B = C) : A * (B * M) = C * M := by
  rw [← Matrix.mul_assoc, h_mul]

/-- A product with basis columns `e` is orthogonal to basis columns `e'` with no common index. -/
lemma inclMatrix_gram_mul_eq_zero (h_ne : ∀ (i : l) (j : m), e' i ≠ e j) :
    (inclMatrix ℂ e')ᴴ * (inclMatrix ℂ e * M) = 0 := by
  rw [mul_mul_eq_of_mul_eq (inclMatrix_gram_eq_zero h_ne), Matrix.zero_mul]

/-- If the index map `e` is injective, the conjugate transpose of `inclMatrix ℂ e`, the matrix whose
`j`-th column is the standard basis vector at `e j`, cancels it on the left. -/
theorem inclMatrix_gram_mul_eq_self (h_inj : ∀ i j : m, e i = e j → i = j) :
    (inclMatrix ℂ e)ᴴ * (inclMatrix ℂ e * M) = M := by
  classical rw [← Matrix.mul_assoc, inclMatrix_gram_eq_one h_inj, Matrix.one_mul]

/-- The Gram matrix in terms of basis columns: `e_a` pairs with `e*_a`, the `x_i` are orthonormal
and `z` has square `-1`. -/
theorem J₁_eq :
    𝔰.J₁ = 𝔰.isotropicCols * 𝔰.dualColsᴴ + 𝔰.dualCols * 𝔰.isotropicColsᴴ +
        𝔰.definiteCols * 𝔰.definiteColsᴴ - 𝔰.zCol * 𝔰.zColᴴ := by
  aesop (add simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply])

/-! ### The explicit elements -/

/-- For q = (a, b) with a complex ϱ×κ and b real ϱ×ϱ, the isometry 1 + XaWᴴ − WaᴴDᴴ + X(sk
b − ½aaᴴ)Dᴴ. Here X, W, D have columns e_i, x_i, e*_i, and sk is `New.skewOfReal`, which makes a
skew-hermitian matrix from a real one. -/
def unipotentOf (q : 𝔰.UnipotentParams) : 𝔰.G₁ :=
  U.of IsHermitianUnit.isUnit
      (1 + 𝔰.isotropicCols * q.1 * 𝔰.definiteColsᴴ - 𝔰.definiteCols * q.1ᴴ * 𝔰.dualColsᴴ +
        𝔰.isotropicCols * (skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)) * 𝔰.dualColsᴴ) <| by
    -- Expand with `J₁_eq` and the orthogonality relations of the columns.
    simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, J₁_eq, Matrix.mul_add,
      Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero]
    module

/-- For h in the unitary group U(κ), the element of G₁ acting as h on X₀ and as the identity on
the other basis vectors. -/
abbrev embedH (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (𝔰.middleGram (1 : ℂ)).G := (toBesselH 𝔰 1 h : 𝔰.G₁)

/-- The lift to G₁ of the upper unitriangular matrix `New.RealPlace.unitriangularMatrix` x of size
ϱ+1: an explicit isometry acting by this matrix on the frame e_0, …, e_{ϱ-1}, z and fixing X₀. -/
def liftUnitriangular (x : UpperEntries 𝔰.n) : 𝔰.G₁ :=
  -- the last column `v` and the upper left block `a` of the unitriangular matrix
  let v : Matrix (Fin 𝔰.ϱ) Unit ℂ := (unitriangularMatrix x).submatrix castSucc fun _ : Unit ↦ 𝔰.top
  let a : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := (unitriangularMatrix x).submatrix castSucc castSucc
  U.of IsHermitianUnit.isUnit
      (𝔰.definiteCols * 𝔰.definiteColsᴴ + 𝔰.zCol * 𝔰.zColᴴ +
        𝔰.isotropicCols * (a * 𝔰.isotropicColsᴴ + v * 𝔰.zColᴴ) +
        (𝔰.dualCols + 𝔰.zCol * vᴴ + (2⁻¹ : ℂ) • (𝔰.isotropicCols * v * vᴴ)) * a.adjugateᴴ *
          𝔰.dualColsᴴ) <| by
    -- `a` has determinant `1`, so its adjugate is its inverse.
    have a_det : a.det = 1 := det_eq_one_of_unitriangular (lev := id) <| by
      simp [a, unitriangularMatrix, Matrix.one_apply]
      lia
    -- Expand with `J₁_eq` and the orthogonality relations of the columns.
    simp [a_det, adjugate_conjTranspose, mul_mul_eq_of_mul_eq (mul_adjugate _),
      mul_mul_eq_of_mul_eq (adjugate_mul _), Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul,
      J₁_eq, Matrix.mul_sub, inclMatrix_gram_mul_eq_zero, inclMatrix_gram_mul_eq_self,
      Matrix.sub_mul]
    module

attribute [irreducible] unipotentOf liftUnitriangular
attribute [simps (attr := local simp) (rhsMd := .default) -isSimp coe_val] unipotentOf liftUnitriangular

/-! ### Membership in the subgroups -/

/-- Each explicit isometry `unipotentOf q` lies in 𝖴⁰ = `besselU0`: it is block upper unitriangular
for the levels `New.BesselIndex.level` and fixes the frame e_0, …, e_{ϱ-1}, z. -/
lemma unipotentOf_mem_besselU0 (q : 𝔰.UnipotentParams) : unipotentOf q ∈ besselU0 := by
  refine mem_besselU0_iff.2 ⟨mem_besselU.2 ?_, by simp [frameMatrix, inclMatrix, ← ext_iff,
    Matrix.mul_apply, Matrix.one_apply, forall_fin_succ', Fin.ne_of_gt]⟩
  -- Off the diagonal the entries are nonzero only at (e_a, x_i), (x_i, e*_b) and (e_a, e*_b),
  -- and the inequalities a, b < ϱ put all three above the block diagonal.
  rintro (a | k | a) (b | l | b) h_level
  case inl.inr.inl | inl.inr.inr | inr.inl.inr.inr =>
    simp [BesselIndex.level] at h_level
    lia
  all_goals simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- The block of `liftUnitriangular x` on the rows and columns of the frame (e_0, …, e_{ϱ-1}, z) is
`unitriangularMatrix x`, the upper unitriangular matrix with entries x above the diagonal. -/
@[simp]
theorem frameMatrix_liftUnitriangular (x : UpperEntries 𝔰.n) :
    frameMatrix (liftUnitriangular x) = unitriangularMatrix x := by
  -- No index comes after the last one, so the last row has no entry right of the diagonal.
  have h_last (i : Fin 𝔰.ϱ) : ¬ last 𝔰.ϱ < i.castSucc := (le_last _).not_gt
  simp [h_last, frameMatrix, inclMatrix, unitriangularMatrix, ← ext_iff, Matrix.mul_apply,
    Matrix.one_apply, forall_fin_succ', Fin.ne_of_gt]

/-- For a family x of entries above the diagonal of a matrix of size `𝔰.n` = ϱ+1, the isometry
`liftUnitriangular x`, which acts on the frame by the unitriangular matrix with entries x, lies in
𝖴 = `besselU`: it is block upper unitriangular for the levels `New.BesselIndex.level`. -/
theorem liftUnitriangular_mem_besselU (x : UpperEntries 𝔰.n) : liftUnitriangular x ∈ besselU := by
  -- The entries are explicit, except in the rows at the e*_a, where the adjugate matters;
  -- `partialUnitriangularGroup_apply_eStar` gives these rows for an element of
  -- `partialUnitriangularGroup ϱ`, the group with the conditions of `besselU` in the columns e_b
  -- alone.
  have h_mem : liftUnitriangular x ∈ partialUnitriangularGroup 𝔰.ϱ := by
    -- each remaining condition is about a position with contradictory levels
    simp [mem_partialUnitriangularGroup, BesselIndex.level, inclMatrix, unitriangularMatrix,
      Matrix.mul_assoc,
      Matrix.add_mul, Matrix.mul_apply, Matrix.one_apply]
    lia
  refine mem_besselU.2 fun i j h_level ↦ ?_
  rcases i with a | k | a
  case inr.inr =>
    refine partialUnitriangularGroup_apply_eStar h_mem (isLt a) j fun b hb ↦ ?_
    rintro rfl
    simp [BesselIndex.level] at h_level
    lia
  all_goals rcases j with b | l | b
  -- `h_mem` covers the columns e_b; the middle block is explicit; the other positions lie above
  -- the block diagonal.
  case inl.inl | inr.inl.inl =>
    exact mem_partialUnitriangularGroup.1 h_mem _ _ h_level (.inl ⟨b.isLt, b.isLt⟩)
  case inr.inl.inr.inl =>
    rcases k with k | ⟨⟩ <;> rcases l with l | ⟨⟩ <;>
      simp [inclMatrix, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  all_goals
    simp [BesselIndex.level] at h_level -- the position is above the block diagonal
    lia

/-- The measure on the frame-fixing unipotent group 𝖴⁰ of G₁. It is the pushforward of Lebesgue
measure on the parameters q under q ↦ `unipotentOf q`. -/
def _root_.GRHReadable.New.Shape.besselHaar₀ : Measure (besselU0 (T := 𝔰.middleGram (1 : ℂ))) :=
  volume.map (β := besselU0) fun q : 𝔰.UnipotentParams ↦ ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩

/-- The measure on the unipotent group 𝖴 of G₁. It is the pushforward of the product of Lebesgue
measure on `UpperEntries 𝔰.n` (the entries above the diagonal of a matrix of size 𝔰.n = ϱ+1) with
`New.Shape.besselHaar₀`, under (x, u) ↦ u · `liftUnitriangular x`. -/
def _root_.GRHReadable.New.Shape.besselHaar : Measure (besselU (T := 𝔰.middleGram (1 : ℂ))) :=
  (volume.prod 𝔰.besselHaar₀).map (β := besselU) fun q ↦
    ⟨q.2.1 * liftUnitriangular q.1, mul_mem q.2.2.1 (liftUnitriangular_mem_besselU q.1)⟩

/-- The measure on G₁ that computes integrals over 𝖴\G₁: Haar measure weighted by a cutoff for the
measure `New.Shape.besselHaar` on 𝖴. -/
abbrev _root_.GRHReadable.New.besselQuotMeasure : Measure 𝔰.G₁ := orbitMeasure 𝔰.besselHaar volume

end New.RealPlace

end UnipotentCoords

/-!
## Bessel functions on G₁ and right convolution

* `New.convolve`: the convolution of a vector-valued function with a complex function on a group.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {𝔰 : Shape} {I : Type*} [Fintype I] [DecidableEq I]
  (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)

/-- A Bessel function on `G₁` with values in `ℂ^I` is a bounded, strongly measurable `F` with two
transformation laws. For `n` in the unipotent group `New.Shape.Form.besselU`, `F (n y) = ψ(n) F y`.
For `h` in `U(κ)` = `U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)` (written `U 1` below), embedded by
`New.RealPlace.embedH`, `F (h y) = rep h (F y)`.

Here `ψ(n)` is `New.wave` of the sum of the entries just above the diagonal of `n` on the frame
`New.Shape.besselFrame`. -/
structure IsBesselFunction (F : 𝔰.G₁ → EuclideanSpace ℂ I) extends IsBoundedMeasurable F where
  /-- `F` transforms by the fixed character `n ↦ wave (simpleRootSum n)` under the unipotent
  group. -/
  map_unipotent_mul : ∀ n ∈ besselU, ∀ y : 𝔰.G₁, F (n * y) = wave (simpleRootSum n) • F y
  /-- `F` transforms by `rep` under `U(κ)`. -/
  map_unitary_mul (h : U 1) (y : 𝔰.G₁) : F (RealPlace.embedH h * y) = toEuclideanCLM (𝕜 := ℂ)
    (rep h) (F y)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GaloisCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Complex points over countable rings, Zariski generic members and Galois coverings

This file collects tools for passing between points of schemes over a countable ring and complex
points, and for building Galois coverings from complex points: extensions of embeddings of countable
rings into ℂ, an injective character of the algebraic closure of a finite field, Zariski generic
members of holomorphic families, reduced closures of families of complex points, and criteria for
coverings to be étale or smooth.

## Main definitions and results

* `New.exists_ringEquiv_extend`: two embeddings of a countable ring, into `ℂ` and into an
  algebraically closed field of the same cardinality, are matched by an isomorphism of the fields
  (Steinitz's classification, relative to the ring).
* `New.exists_ringHom_complex_extend` lets one view a point over a field of cardinality at most that
  of ℂ as a complex point, compatibly with given embeddings of a countable base ring in the field
  and in ℂ.
* `New.Variety.exists_generic_member`: if `X` is locally of finite type over a countable ring and
  `φ` is a holomorphic family of complex points of `X` on a connected open set `U`, some `φ b`
  specialises, in the Zariski topology, to every `φ c`.
* `New.Variety.ReducedClosure`: the reduced closure in a finite product of schemes over `S` of a
  family of complex points; `New.Variety.ReducedClosure.exists_lift` constructs maps between two
  such closures.
* `New.Variety.isGaloisCovering_of_complex_points`: over a countable domain whose maps to fields of
  characteristic 0 are injective, a surjective map from a proper to a separated scheme, with a
  finite group acting simply transitively on its fibres of complex points, is a Galois covering.
* `New.Variety.IsGaloisCovering.smoothOfRelativeDimension_baseChange`: for a Galois covering
  `W → Z` over a domain `R`, with `W` proper and reduced and `Z` separated and smooth, the base
  change of `W` to a field of characteristic 0 containing `R` is smooth.

Notions from other files:
* `New.Variety.IsGaloisCovering`: Δ is a finite group of automorphisms of W over c : W → Z, c is
  surjective, and Δ acts simply transitively on the fibres of c on points with values in fields of
  characteristic 0.
* `New.LandsIn t U`: the morphism t lands in the open U, that is, the preimage of U is everything.
* `New.HolomorphicAt φ w`: for every function regular on an open set containing φ w, the nearby
  members of the family φ land in that open set and the function pulls back to one analytic at w.
  The parameter space is a finite-dimensional complex normed space (`FinComplexSpace`).
* `New.IsSeparatingFamily ξ`: the scheme is reduced and the complex points ξ z are dense in it.

## Relation to the literature

The isomorphisms of fields come from Steinitz's theorem, and the étaleness criterion is that of
Chase–Harrison–Rosenberg.
-/

noncomputable section

/-! ## Steinitz's theorem relative to a countable ring -/

/-! ## Extension of embeddings of a countable ring into ℂ -/

/-!
## A faithful character of the units of the algebraic closure of a finite field

`New.faithfulChar k` is chosen among the injective multiplicative characters from the algebraic
closure of the finite field `k` to `ℂ`. `New.exists_injective_mulChar` shows that such a character
exists, using Teichmüller lifts to Witt vectors, so the chosen character is injective
(`New.faithfulChar_injective`).
-/

namespace New.Variety

/-!
## Zariski generic members of holomorphic families of complex points

Idea: over a countable base, an affine open of finite type has countably many functions, so Baire's
theorem and the identity theorem give a `b` at which no function vanishes unless it vanishes along
all of `φ` nearby.
-/

/-! ## Reduced closures in products and Galois coverings -/

section GaloisCovers

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.RingHom _root_.CategoryTheory.Over _root_.GRHReadable.Set _root_.Set _root_.AlgebraicGeometry.Scheme _root_.IsArtinianRing _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits.Pi _root_.CategoryTheory.Limits.pullback _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Module _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.FormallyUnramified _root_.AlgebraicGeometry.LocallyQuasiFinite _root_.AlgebraicGeometry.IsOpenImmersion _root_.IsLocalization _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure

attribute [local instance low] Fintype.ofFinite

/-- Let `b` be a complex point of a scheme `S`, let `Z j` be finitely many schemes over `S`, and let
`F j a` be a complex point of `Z j` over `b` for each `a : A`. A reduced closure of the tuples
`(F j a)_j` is a reduced closed subscheme `W` (the field `scheme`) of the product of the `Z j` over
`S`, with a dense family of complex points that lift these tuples. -/
structure ReducedClosure {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J]
    {Z : J → Over S} (F : (j : J) → A → (Over.mk b ⟶ Z j)) where
  /-- The closure, a scheme over `S`. -/
  scheme : Over S
  /-- The inclusion of `scheme` in the product of the `Z j`. -/
  incl : scheme ⟶ ∏ᶜ Z
  /-- The complex point of `scheme` indexed by `a`. -/
  point (a : A) : Over.mk b ⟶ scheme
  /-- The point `point a` lies over the point `(F j a)_j` of the product. -/
  point_incl (a : A) : point a ≫ incl = Pi.lift fun j : J ↦ F j a
  /-- `incl` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion incl.left
  /-- `scheme` is reduced and its points `point a` are dense in it. -/
  isSeparatingFamily : IsSeparatingFamily fun a : A ↦ (point a).left

attribute [instance] ReducedClosure.isClosedImmersion

-- `S` is the base scheme, `b` a complex point of it, and `F j a` a complex point of the factor
-- `Z j` over `b`, for `j` in the finite set `J` and `a` in the index set `A`.
variable {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J] {Z : J → Over S}
  {F : (j : J) → A → (Over.mk b ⟶ Z j)}

/-- The morphism from the closure `C.scheme` to the factor `Z j`: the inclusion into the product
followed by the `j`-th projection. -/
def ReducedClosure.proj (C : ReducedClosure F) (j : J) : C.scheme ⟶ Z j := C.incl ≫ Pi.π Z j

@[simp]
lemma ReducedClosure.point_comp_proj (C : ReducedClosure F) (a : A) (j : J) :
    C.point a ≫ C.proj j = F j a := by
  simp [proj, reassoc_of% point_incl]

end GaloisCovers

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `New.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`New.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `New.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `New.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `New.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `New.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `New.Variety.ModuliPoint.act` and the isomorphisms `New.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `New.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `New.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `New.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.IntegralModel.TowerExistence`
for sources.
-/

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open _root_.NumberField _root_.ConjAct _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.ComplexOrder _root_.Pointwise

namespace New

export CMBase (v₀)

end New

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `New.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `New.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

section PeriodLattice

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New.Variety

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {g g' : GL n (𝔸f E)}
  {V : Type} {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E}
  [FinComplexSpace V] {Q : RealVectors E n ≃L[ℝ] V}

/-! ### The embedding by the CM type and the lattices -/

omit [Fintype n] [DecidableEq n] in
/-- The image of `Eⁿ` under the CM embedding is dense in `(E ⊗ ℝ)ⁿ`. -/
lemma denseRange_toRealVectors : DenseRange (toRealVectors (E := E) (n := n)) :=
  .piMap fun _ ↦ denseRange_Φ

/-- The lattice `classLattice g ⊥ Q` of rational vectors `y` with `g⁻¹ y` integral is discrete in
`V`. -/
instance instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion : DiscreteTopology (classLattice g ⊥ Q) := by
  -- A compact set `K` holds finitely many lattice points: they come from rational vectors in the
  -- compact adelic set `Q⁻¹ K × g Ô ^ n`, and the rational vectors form a lattice
  -- (`isCovolOneLattice_ratVectors`).
  refine continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.mpr fun K hK ↦ ?_)
  let f (p : V × (n → 𝔸f E)) (i : n) : (InfinitePlace E → ℂ) × 𝔸f E :=
    (Q.symm p.fst i, ((g : Matrix n n (𝔸f E)) *ᵥ p.snd) i)
  have h_compact : IsCompact (f '' K ×ˢ {x : n → 𝔸f E | ∀ i : n, x i ∈ Ô E}) :=
    (hK.prod (isCompact_pi_infinite fun _ : n ↦ isCompact_Ô)).image_of_continuous _
  refine isCovolOneLattice_ratVectors.finite_preimage h_compact
    |>.image (fun y : n → E ↦ Q (toRealVectors y)) |>.preimage injOn_subtype_val |>.subset ?_
  rintro ⟨_, y, hy, rfl⟩ hy_mem
  -- `y` comes from the pair `(Q y, g⁻¹ y)` of the compact set, since `g⁻¹ y` is integral.
  have h_image : f (Q (toRealVectors y), frameCoords g y) =
      (toAdele (E := E)).toAddMonoidHom.compLeft n y := by
    aesop (add simp frameCoords)
  exact ⟨y, ⟨(Q (toRealVectors y), frameCoords g y), ⟨hy_mem, torsionClass_eq_zero.mp hy⟩, h_image⟩,
    rfl⟩

/-- A discrete `classLattice g S Q` is a full lattice in `V`: it spans `V` over `ℝ`. -/
instance instIsZLatticeRealClassLattice [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q) := by
  -- The real span is closed, so it is enough to reach the dense set of rational points; each has
  -- a nonzero multiple in the lattice, since its class is torsion. The `w` with `Q w` in the
  -- real span form the preimage of a finite-dimensional subspace, hence a closed set.
  have h_closed : IsClosed ((span ℝ (classLattice g S Q : Set V)).comap
      (Q : RealVectors E n →ₗ[ℝ] V) : Set (RealVectors E n)) :=
    Submodule.closed_of_finiteDimensional _
  refine ⟨eq_top_iff'.mpr (Q.surjective.forall.mpr
    (isClosed_property denseRange_toRealVectors h_closed fun y ↦ ?_))⟩
  obtain ⟨m, hm, hy⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass g y)
  -- `m y` is a lattice vector, and `Q (m y) = m Q y`
  have h_class : frameTorsionClass g (m • y) ∈ S := by simp only [map_nsmul, hy, zero_mem]
  have h_image : ((Q : RealVectors E n →+ V).comp toRealVectors) (m • y) =
      (m : ℝ) • Q (toRealVectors y) := by
    simp [map_nsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
  exact (smul_mem_iff (span ℝ (classLattice g S Q : Set V)) (Nat.cast_ne_zero.mpr hm)).mp
    (subset_span ⟨m • y, h_class, h_image⟩)

end New.Variety

end PeriodLattice

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.PEL end GRHReadable.New.PEL
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# PEL data, the adelic Riemann form and theta coordinates of polarised period maps

Let `E` be a CM field with ring of integers `𝓞 E`. The file sets up the PEL data for the moduli
problem of abelian schemes with an action of `𝓞 E`. It studies polarised period maps
`x : New.ThetaTori.PeriodMap` for such data `D`. With `T = D.dualTorsion` the kernel of the
polarisation, of odd order, and `L = D.lagrangian ≤ T` Lagrangian, the file constructs lattices over
groups of torsion classes and canonical theta coordinates `θ_t` for `t ∈ T`.

## Main definitions and results

* `New.PEL`: the data (rank, polarization type, level, theta structure) and their numerical
  conditions. `New.PEL.levelTorsion` is the torsion of the level.
* `New.PEL.HasClassLaws`: the laws required of the class of the embedding line bundle.
* `New.ThetaTori.PeriodMap`: a period map onto a complex vector space, with a polarisation whose
  Riemann form pulls back to `New.Variety.polarisationForm`.
* `New.Variety.fourierChar_polarisationForm`: if `gᴴ β g = a · 1`, its exponential is a value of
  `New.ψf` in the coordinates of `g`.
* `New.ThetaTori.PeriodMap.latticeOver`: the lattice in `V` over a group `S` of torsion classes.
  `New.ThetaTori.PeriodMap.periodLattice` is the lattice for `S = 0`, and its dual for the Riemann
  form is the lattice over `T` (`New.ThetaTori.PeriodMap.dualLattice_periodLattice`).
* `New.ThetaTori.PeriodMap.thetaCoord`: for `t ∈ T`, the normalised translate `θ_t` by a lift of `t`
  of the theta function `New.ThetaTori.PeriodMap.lagrangianTheta` for the
  lattice over `L`. That theta function is unique up to a scalar.
* `New.ThetaTori.PeriodMap.formSpan_eq_normBall`,
  `New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`: at a valuation of good reduction, the forms
  of degree `r^j` in the `θ_t` fill a ball of theta functions. The `θ_t` have no common zero.

Notions from other files:
* `New.ψf`: the standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Variety.toRealVectors`: the additive map E^n → (∏_v C)^n applying the CM-type embedding
  x ↦ (Φ_v(x))_v to each coordinate.
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with
  f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L.
* `New.RealComplexForm.thetaShift`, `New.ThetaTori.normalizedShift`: the twisted translation
  f ↦ exp(−B(a,z) − B(a,a)/2)·f(z + a), and the same divided by the multiplier at a.
* `New.AdelicTorsion`, `New.Variety.frameTorsionClass`: the torsion O_E-module (𝔸_f / Ô)ⁿ of
  n-tuples of finite adeles of E modulo integral ones (an adelic model of (E / O_E)ⁿ), and the
  O_E-linear map sending y in Eⁿ to the class of the adelic vector g⁻¹y in it.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert`
and `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

/-!
## PEL data, good primes and the class laws of a line bundle

* `New.PEL.IsGoodAt`: the ideals of `𝓞 E` at which the data are good.

`star` is complex conjugation, and `New.Pic` is written additively.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.New.Variety _root_.Submodule _root_.GRHReadable.New.Variety.ThetaNull

variable {E : Type} [Field E] [CMBase E] {m : Type} [Fintype m]

variable (E)

namespace PEL

variable {E} (D : PEL E)

/-- The `𝓞 E`-submodule of classes in the torsion module killed by the level `𝔑`. -/
def levelTorsion : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
  torsionBy (𝓞 E) (AdelicTorsion E D.Index) D.level

end PEL

end New

/-!
## The Riemann form on rational vectors and its adelic character value

* `New.Variety.polarisationForm`: the form `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)`.
-/

/-!
## Lattices of polarised period maps and the theta coordinates θ_t

* `New.ThetaTori.ThetaTorus`: period maps on which `𝓞 E` acts by the standard diagonal maps.

The multiplier `New.ThetaTori.PeriodMap.multiplier` is `χ(u) = exp (π i e(β₁ u, u))`, with `e` the
Riemann form of `x.automorphyForm` and `β₁ = D.rescaledBeta`, for which `β₁ + β̄₁ = 1`. The phase
`x.automorphyForm.riemannPhase u w` is exp(2πi·e(u, w)).
-/

namespace New

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-- The multiplier χ is a semicharacter of the lattice over `D.lagrangian` for B. -/
instance isAppellHumbert_latticeOver_lagrangian :
    IsAppellHumbert (L := x.latticeOver D.lagrangian) x.automorphyForm x.multiplier :=
  x.isAppellHumbert_of_le le_rfl

/-- Every vector of the dual of the lattice over `S`, for the Riemann form of `x.automorphyForm`, is
rational: it lies in the lattice over `⊤`. -/
lemma dualLattice_le_latticeOver_top :
    x.automorphyForm.dualLattice (L := x.latticeOver S) ≤ x.latticeOver ⊤ := by
  -- Some `N ≠ 0` multiplies the dual of `x.periodLattice` into `x.periodLattice`, so dual vectors
  -- are rational.
  obtain ⟨N, hN, h_mul⟩ := x.isAppellHumbert_periodLattice.exists_nsmul_mem_of_mem_dualLattice
  intro u hu
  have h_dual : u ∈ x.automorphyForm.dualLattice (L := x.periodLattice) :=
    fun l hl ↦ hu l (x.latticeOver_mono bot_le hl)
  exact x.latticeOver_mono le_top ((x.nsmul_mem_latticeOver hN).1 (h_mul u h_dual))

/-- The dual of the period lattice for the Riemann form of `x.automorphyForm` is the lattice over
`T = D.dualTorsion`. -/
lemma dualLattice_periodLattice : x.automorphyForm.dualLattice = x.latticeOver D.dualTorsion := by
  -- Dual vectors are rational, and `T` is the annihilator of the zero subgroup.
  rw [← inf_of_le_left x.dualLattice_le_latticeOver_top,
    x.dualLattice_inf_latticeOver_top D.mem_dualTorsion]

/-- The lattice over `D.lagrangian` is discrete. -/
instance discreteTopology_latticeOver_lagrangian : DiscreteTopology (x.latticeOver D.lagrangian) :=
  -- `x.latticeOver D.lagrangian` lies in `x.latticeOver D.dualTorsion`, the dual lattice of
  -- `x.periodLattice`.
  isFullRankLattice_dualLattice.toDiscreteTopology.of_subset
    ((x.latticeOver_mono D.lagrangian_le_dualTorsion).trans x.dualLattice_periodLattice.ge)

/-! ### The bicharacter on `T` and the theta coordinates -/

/-- Let `u` and `x.periodPoint y` lie in `x.latticeOver D.dualTorsion`, the image in V under the
period map of the vectors of Eⁿ whose class `frameTorsionClass g` in `(𝔸f / Ô)ⁿ` lies in T, and let
`frameTorsionClass g z = frameTorsionClass g y`. Then e(β₁u, y) and e(z, ⌊|T|/2⌋u) differ by an
integer, so their phases `x.automorphyForm.riemannPhase` agree. Here e is the Riemann form of B,
β₁ = |T|β − ⌊|T|/2⌋ acts on V through `x.intAction`, and y and z stand for their points
`x.periodPoint` in V. -/
lemma riemannPhase_rescaledBeta_eq (hu : u ∈ x.latticeOver D.dualTorsion)
    (hy : x.periodPoint y ∈ x.latticeOver D.dualTorsion)
    (hzy : frameTorsionClass g z = frameTorsionClass g y) :
    x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.periodPoint y) =
      x.automorphyForm.riemannPhase (x.periodPoint z) ((Nat.card D.dualTorsion / 2) • u) := by
  -- Write `rescaledBeta = #T • β - ⌊#T / 2⌋`. The term in `#T • β` is integral, as `#T • u` lies in
  -- `x.periodLattice`; in the other term `y` may be replaced by `z`, as the two differ by a vector
  -- of `x.periodLattice`.
  obtain ⟨m₁, hm₁⟩ :
      ∃ m : ℤ, x.automorphyForm.riemannForm (x.periodPoint y)
        (x.intAction D.β (Nat.card D.dualTorsion • u)) = m :=
    x.dualLattice_periodLattice.ge hy _
      (x.intAction_mem_periodLattice D.β _ (x.card_nsmul_mem_periodLattice hu))
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℤ, x.automorphyForm.riemannForm u (x.periodPoint z - x.periodPoint y) =
    m :=
    x.dualLattice_periodLattice.ge hu _ (x.sub_mem_periodLattice_iff.mpr hzy)
  set k : ℕ := Nat.card D.dualTorsion / 2 with hk
  have h_rescaled : x.intAction D.rescaledBeta u =
      x.intAction D.β (Nat.card D.dualTorsion • u) - k • u := by simp [rescaledBeta, hk]
  -- The two Riemann forms differ by the integer `-m₁ + k m₂`, where `k = ⌊#T / 2⌋`.
  have h_diff : x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) (x.periodPoint y) =
      x.automorphyForm.riemannForm (x.periodPoint z) (k • u) + ((-m₁ + k * m₂ : ℤ) : ℝ) := by
    have h_beta_eq :
        x.automorphyForm.riemannForm (x.intAction D.β (Nat.card D.dualTorsion • u))
          (x.periodPoint y) = -m₁ := by
      rw [riemannForm_swap, hm₁]
    rw [map_sub] at hm₂
    rw [h_rescaled, map_sub, LinearMap.sub_apply, h_beta_eq, map_nsmul, LinearMap.smul_apply,
      map_nsmul, riemannForm_swap u (x.periodPoint z), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (k : ℝ) * hm₂
  have h_int_phase : Real.fourierChar (((-m₁ + k * m₂ : ℤ) : ℝ)) = 1 :=
    fourierChar_eq_one_iff.mpr ⟨_, rfl⟩
  simp only [RealComplexForm.riemannPhase, h_diff, map_add_eq_mul, h_int_phase, mul_one]

/-- For u in the lattice over T, the additive character t ↦ exp(2πi·e(β₁u, a_t)) of T, with e
the Riemann form of B and a_t the chosen lift of t. -/
def bicharacter (h : u ∈ x.latticeOver D.dualTorsion) : AddChar D.dualTorsion ℂ where
  toFun s := x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.torsionLift s)
  map_zero_eq_one' := by simp
  -- By `riemannPhase_rescaledBeta_eq` the value depends only on the class of the representative,
  -- and `ratLift g s + ratLift g t` represents `s + t`.
  map_add_eq_mul' s t := by
    simp [riemannPhase_rescaledBeta_eq (z := ratLift g s + ratLift g t),
      riemannPhase_rescaledBeta_eq _ h _ rfl, add_mem, h, RealComplexForm.riemannPhase, torsionLift,
      periodPoint, map_add_eq_mul]

/-- The theta functions for the lattice over the Lagrangian subgroup form a line: there is a
nonzero one of which all are complex multiples. -/
lemma exists_generator_thetaSpace :
    ∃ θ : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
      θ ≠ 0 ∧ ∀ f : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
        ∃ c : ℂ, c • θ = f := by
  -- The lattice is its own dual, and the square of the dimension is its index in the dual.
  have h_self_dual :
      x.automorphyForm.dualLattice (L := x.latticeOver D.lagrangian) = x.latticeOver D.lagrangian :=
    (inf_of_le_left x.dualLattice_le_latticeOver_top).symm.trans
      (x.dualLattice_inf_latticeOver_top D.mem_lagrangian)
  have h_finrank :
      Module.finrank ℂ (x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier)
        = 1 := by
    simpa [h_self_dual] using x.isAppellHumbert_latticeOver_lagrangian.finrank_thetaSpace_sq
  exact finrank_eq_one_iff'.1 h_finrank

/-- A chosen generator of the line of theta functions for the lattice over the Lagrangian
subgroup. -/
def lagrangianTheta : V → ℂ :=
  x.exists_generator_thetaSpace.choose

lemma lagrangianTheta_mem_thetaSpace_lagrangian :
    x.lagrangianTheta ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      x.multiplier :=
  x.exists_generator_thetaSpace.choose.prop

/-- The theta coordinate at `t`: the normalised translate of `x.lagrangianTheta` by the chosen
lift of `t`. -/
def thetaCoord : V → ℂ :=
  normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.torsionLift t) x.lagrangianTheta

/-- The theta coordinate `θ_t` is a theta function of type `(B, χ)` for the period lattice. -/
@[simp] lemma thetaCoord_mem_thetaSpace :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace x.multiplier := by
  -- `x.lagrangianTheta` is a theta function for the larger lattice `x.latticeOver D.lagrangian`,
  -- and `x.torsionLift t` lies in the dual of `x.periodLattice`.
  obtain ⟨h_diff, h_eq⟩ := x.lagrangianTheta_mem_thetaSpace_lagrangian
  have h_gen : x.lagrangianTheta ∈ x.automorphyForm.thetaSpace x.multiplier :=
    ⟨h_diff, fun l hl ↦ h_eq l (x.latticeOver_mono bot_le hl)⟩
  have h_dual : x.torsionLift t ∈ x.automorphyForm.dualLattice := by
    simp [dualLattice_periodLattice, torsionLift]
  exact smul_mem _ _ (thetaShift_mem_of_mem_dualLattice h_dual h_gen)

end PeriodMap

end ThetaTori

namespace ThetaTori

namespace PeriodMap

attribute [irreducible] thetaCoord bicharacter

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.MultiplicativeNorm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good reduction of theta tori from shift bounds on kernels of multiplications

The file gives a criterion for the main condition of good reduction of a torus `V / L` with
multiplications `New.ThetaTori.IsHermitianAction`. The condition
(`New.ThetaTori.HasMultiplicativeNorm`) is that the sup norm of sizes of theta functions is
multiplicative at the valuation `v`. The tool is a shift bound: `A.HasShiftBound v w C` (`w` has
the constant `C` in degree `A`) says `φ y ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)` for all sizes `φ` of theta
functions of degree `A` and all torsion points `y`. Constants are obtained on the kernels of
multiplications `c` and descend along `c`, which gives multiplicativity.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker`: under arithmetic conditions on `c`,
  its kernel has the constant `1`.
* `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
  `New.ThetaTori.IsHermitianAction.eventually_hasShiftBound`: a constant descends along `c`; some
  constant exists.
* `New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`: if such `c`
  have arbitrarily small inverses, `New.ThetaTori.HasMultiplicativeNorm` holds.
* `New.ThetaTori.hasMultiplicativeNorm_of_expanding`: the multiplicative norm from arithmetic
  conditions on `R`, `B` and `p`.
* `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one`: let `v` be a valuation on `ℂ`
  whose valuation ring receives `𝓞 E` compatibly with `Φ v₀`, over a prime that is good for `D`.
  Then a theta torus has good reduction for `v`, and the order of `D.dualTorsion` is a unit.

Notions from other files:
* `New.ThetaTori.IsHermitianAction.multiplier`: The canonical multiplier x ↦ exp(πi E(βx, x)) of the
  hermitian data, where E is the Riemann form of B.
* `New.ThetaTori.HasGoodReduction`: a polarisation whose dual lattice is mapped into the lattice by
  a `v`-unit, a level `r > 1` that is a `v`-unit, and a multiplicative sup norm of theta functions
  on the torsion points.

## Relation to the literature

Known result: Good reduction of unitary PEL abelian varieties, in analytic form without toric
degeneration. Suppose a torus with polarisation prime to p has non-unit multipliers that expand
arbitrarily, divide a power of p and are prime to their conjugates, and whose conjugates have unit
determinant on the Lie algebra. Then the supremum of a valuation of theta values at torsion points
is multiplicative. Source: K.-W. Lan, Elevators for degenerations of PEL structures, Math. Res.
Lett. 18 (2011); R. Kottwitz, Points on some Shimura varieties over finite fields, J. Amer. Math.
Soc. 5 (1992), §5 (division algebra case); for the CM case B. Conrad, Semistable reduction for
abelian varieties (notes), Prop. 6.3, after Serre and Tate, Ann. of Math. 88 (1968).
-/

/-!
## Shift bounds on kernels of multiplications and the multiplicative norm

Conventions: `h.normShift x` is translation of functions by `x` with the factor of automorphy of
`B`, divided by the multiplier `h.multiplier x`; `h.MulKernel c` is `c⁻¹ L / L`. The size
`New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is `v (exp (-B x x / 2) * f x)`.
`New.ThetaTori.LatticeForm.sizes` is the set of sizes of theta functions of a given degree `B`, for
every multiplier `χ` such that `(B, χ)` is of ample type (`New.ThetaTori.IsAmpleType`:
Appell–Humbert data with positive Riemann form, `χ` of finite order on `L`).
-/

namespace New.ThetaTori.IsHermitianAction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.NNReal _root_.NNReal _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.Filter _root_.FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

include h

/-! ### Normalised translations, sizes and torsion points -/

variable [Module.Finite ℤ R]

/-! ### The theta identity and the kernel of a multiplication -/

omit h in
/-- If `S ≤ max (√T) (ρ * S)` in `ℝ≥0` with `ρ < 1`, then `S ^ 2 ≤ T`. -/
theorem _root_.GRHReadable.NNReal.sq_le_of_le_max_sqrt_mul {S T ρ : ℝ≥0} (hρ : ρ < 1)
    (h_le : S ≤ max (NNReal.sqrt T) (ρ * S)) : S ^ 2 ≤ T := by
  rw [← NNReal.le_sqrt_iff_sq_le, ← not_lt]
  intro h_lt
  exact (max_lt h_lt (mul_lt_of_lt_one_left (pos_of_gt h_lt) hρ)).not_ge h_le

/-! ### The contraction argument -/

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteMultiplier
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsSaturating end GRHReadable.New.IsSaturating
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite Heisenberg datum, its lattice vacuum and the finite multiplier

This file treats the finite part of the standard Heisenberg model on vectors `ι → 𝔸f E` of finite
adeles of a CM field `E`. The elements `j`, `α` and the character `υ` come from `New.WeilData`, and
`New.ψf` is the standard character. We write `Ô` for `New.Ô E`, `ψ₀` for the complex character
`New.stdLattice.selfDualAddChar E`, z ↦ `ψf (j α ᾱ z)`, `x* y` for `star x ⬝ᵥ y`, and `c₀` for the
integral element `WeilData.traceOne` of `E`, which satisfies `c₀ + star c₀ = 1`. This file builds
the finite Heisenberg datum and its vacuum on the standard lattice. It defines the finite multiplier
`Δ_f` through saturating matrices and proves its laws on the finite unitary group `New.Gf`. It also
proves a lemma that fixes a sign by a congruence modulo `4`.

## Main definitions and results

* `New.stdLattice.isVacuum_finVac`: `New.stdLattice.finVac` is a vacuum (`New.Heisenberg.IsVacuum`)
  for `New.stdLattice.finHeisenberg`. The convolution identity follows from
  `New.stdLattice.finVac_add` and the self-duality of the lattice.
* `New.glMultiplier`, `New.glMultiplier_mul_diagGL_mul`: the multiplier on `GL_ι(𝔸_f)` and its value
  in terms of elementary divisors, from which its laws are read off.
* `New.finMultiplier`: its restriction to the finite unitary group `New.Gf`, with
  `New.finMultiplier_inv`, `New.norm_finMultiplier_sq`, `New.upsilon_mul_finMultiplier` and
  `New.finMultiplier_eq_of_supportedOn`.

Notions from other files:
* `New.WeilData`: Weil data on a CM field E with a primitive 5040th root of unity, so that E/E⁺ is
  unramified at the finite places. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in the
  CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.Heisenberg.IsVacuum`: a vacuum for β and μ is a continuous, integrable, even, real function e
  with e(0) = 1 and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## A sign from a real sum of roots of unity over orbits of order four

`New.eq_one_of_apply_apply_eq_neg` determines a sign from a Gauss-type sum by a congruence modulo
`4`.
-/

namespace New.stdLattice

/-!
## The standard lattice, the character ψ₀ and the finite Heisenberg datum

* `New.stdLattice.semichar`, `New.stdLattice.finVac`: the function `x ↦ ψ₀ (c₀ x* x / 2)`, and the
  same function set to `0` off the lattice.
-/

section FiniteHeisenberg

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.Circle _root_.GRHReadable.New.WeilData

/-! ### The lattice and the character -/

/-! ### The vacuum and the Heisenberg datum -/

end FiniteHeisenberg

/-!
## The twisted lattice indicator as a vacuum

* `New.stdLattice.mem_stdLattice_iff_selfDualAddChar`, `New.integral_selfDualAddChar_stdLattice`:
  the lattice is self-dual for `selfDualAddChar (y* x)`, so `y ↦ selfDualAddChar (x* y)` integrates
  over it to `1` or `0` as `x` lies in it or not.
-/

end New.stdLattice

/-!
## The finite multiplier Δ_f and its laws

The finite part `Δ_f` of the multiplier that normalises the Weil representation. For `g` in
`GL_ι(𝔸_f)` choose `u` with `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`; then `Δ_f g = χ_f (det u)`, where
`χ_f = υ |·|^(-1/2)` and `υ` is the splitting character of the Weil data `New.WeilData`.

* `New.IsSaturating`, `New.IsSaturating.exists_isSaturating`: the relation between `g` and `u`, in a
  form that makes sense over any subring of a ring, and the existence of `u`.
* `New.glMultiplier`, `New.IsSaturating.glMultiplier_eq`, `New.glMultiplier_mul_of_mem`: the
  multiplier on `GL_ι(𝔸_f)`; it does not depend on `u` and is bi-invariant under `GL_ι(Ô)`.
* `New.glMultiplier_mul_diagGL_mul`: its value in terms of the elementary divisors of `g`.

Notions from other files:
* `New.cutGL`: For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of
  GL_n(A).
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.Valued _root_.GRHReadable.New.IsSaturating

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

/-! ### The multiplier on `GL_ι(𝔸_f)` -/

/-! ### The formula in the elementary divisors, and the laws -/

attribute [local simp] _root_.GRHReadable.New.chiAdelic
omit [WeilData E] in
/-- For a bijection `e : n ≃ ι ⊕ κ` and `x`, `y` in `GL_ι(Ô)`, `GL_κ(Ô)`, the block diagonal
matrix of `x` and `y`, relabelled along `e`, lies in `GL_n(Ô)`. -/
lemma reindexGL_blockGL_mem_intGL [DecidableEq κ] {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ ι ⊕ κ) {x : GL ι (𝔸f E)} {y : GL κ (𝔸f E)} (hx : x ∈ intGL ι (Ô E))
    (hy : y ∈ intGL κ (Ô E)) : reindexGL e.symm (blockGL (x, y)) ∈ intGL n (Ô E) := by
  simp only [mem_intGL, ← map_inv] at hx hy ⊢
  -- Without `-coe_units_inv` the entries of `x⁻¹` become those of a matrix inverse.
  simp [hx, hy, e.forall_congr_left, -coe_units_inv]

/-- For an invertible finite adelic matrix h over the CM field E with Weil data, write
Δ_f(h) = `glMultiplier h`, which is χ_f(det u) for a matrix u with uÔ^ι = Ô^ι ∩ h⁻¹Ô^ι, where
χ_f = υ|·|^(-1/2). Δ_f is multiplicative on blocks: if an invertible finite adelic matrix G is,
after reindexing by a bijection e, block diagonal with invertible blocks g and g′, then
Δ_f(G) = Δ_f(g)Δ_f(g′). -/
lemma glMultiplier_fromBlocks [DecidableEq κ] (g' : GL κ (𝔸f E)) {n : Type*} [Fintype n]
    [DecidableEq n] (e : n ≃ ι ⊕ κ) {G : GL n (𝔸f E)}
    (h_block : G.val = (fromBlocks g.val 0 0 g'.val).submatrix e e) :
    glMultiplier G = glMultiplier g * glMultiplier g' := by
  -- The elementary divisors of `G` are those of `g` together with those of `g'`.
  obtain ⟨k₁, hk₁, l₁, hl₁, d₁, rfl⟩ := exists_eq_mul_diagGL_mul g
  obtain ⟨k₂, hk₂, l₂, hl₂, d₂, rfl⟩ := exists_eq_mul_diagGL_mul g'
  let block : GL ι (𝔸f E) × GL κ (𝔸f E) →* GL n (𝔸f E) :=
    (reindexGL e.symm).toMonoidHom.comp blockGL
  have h_diag : block (diagGL d₁, diagGL d₂) = diagGL (Sum.elim d₁ d₂ ∘ e) :=
    Units.ext (by simp [block, fromBlocks_diagonal, e.forall_congr_left])
  have hG : G = block (k₁, k₂) * diagGL (Sum.elim d₁ d₂ ∘ e) * block (l₁, l₂) := by
    rw [← h_diag, ← map_mul, ← map_mul]
    exact Units.ext (h_block.trans (by simp [block]))
  rw [hG, glMultiplier_mul_diagGL_mul (k := block (k₁, k₂)) (k' := block (l₁, l₂))
      (reindexGL_blockGL_mem_intGL e hk₁ hk₂) (reindexGL_blockGL_mem_intGL e hl₁ hl₂),
    glMultiplier_mul_diagGL_mul hk₁ hl₁, glMultiplier_mul_diagGL_mul hk₂ hl₂]
  -- The product over `n` is the product over `ι ⊕ κ`, which splits into two products.
  simpa using e.prod_comp fun j : ι ⊕ κ ↦ chiFin (denominatorIdele (Sum.elim d₁ d₂ j))

/-! ### The multiplier on the finite unitary group -/

end New

namespace New.stdLattice

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.FockSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed Schrödinger–Fock models and rapid sections with prescribed values

A mixed model reads a vector `Φ` of a large Fock space `New.Fock.fockSpace` as a function
`x ↦ h.slice x Φ` on `ℂ ^ p` with values in a smaller Fock space. An adapted splitting of a
hermitian space induces one at the infinite places (`New.Space.Splitting.IsAdapted.mixedModel`). A
vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N
v = ∫⁻ y, (1 + ‖y‖) ^ N * ‖v y‖ ∂normalizedVolume` are finite; `New.Fock.realWeil` is the Weil
representation.

The file shows that the values of a mixed model decay rapidly. It also constructs Schwartz vectors
with prescribed smooth compactly supported values, using Fourier inversion in `x` and non-stationary
phase.

## Main definitions and results

* `New.Fock.MixedModel`: the structure, described by the action of the Heisenberg operators
  `New.Fock.realHeisenbergOp` and by the value of the vacuum.
* `New.Fock.MixedModel.exists_fockMoment_slice_le`: the values decay rapidly in `x`, in the moments
  `New.Fock.fockMoment`.
* `New.Fock.MixedModel.exists_isSchwartzVector_slice_eq`: if `τ` is smooth of compact support, `u`
  is a smooth unitary family and `ξ` is a Schwartz vector, then `x ↦ τ x • realWeil (u x) ξ` is
  `x ↦ h.slice x Φ` for a Schwartz vector `Φ`.

Notions from other files:
* `New.Fock.fockSpace`: the Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, e the Gaussian exp(−|x|²/2), under the L¹ norm for the measure `New.Fock.normalizedVolume` on
  ℂ^ι.
* `New.Fock.vacVector`: the Gaussian exp(−|x|²/2) regarded as an element of the Fock space.
* `New.Fock.realHeisenberg`: for signs ε, the Heisenberg datum on ℂ^ι given by the continuous
  unit-modulus bicharacter β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx), where ε stands for
  `signMatrix ε`, the diagonal matrix of the signs.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New.Fock

/-! ## Mixed Schrödinger–Fock models and rapid decay of their values -/

section MixedFockModel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.New.Exchange

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ε' : ι' → ℤˣ)
  (ε : ι → ℤˣ) (p : Type*) [Fintype p] [DecidableEq p]

/-- A mixed (Schrödinger–Fock) model for a decomposition `ℂ^ι' = L ℂ^p + I ℂ^ι + K ℂ^p`: a vector
`v` of the large Fock space is read as the function `a ↦ slice a v` on `ℂ^p` with values in the
small one. The Heisenberg operator of `L a' + I w + K b` translates `a` by `a'`, acts by `w`
on the value and multiplies by `exp (i Im b* (2 a + a'))`. The vacuum is `exp (-|a|²)` times
the small vacuum. -/
structure MixedModel where
  /-- The matrix of the directions that translate the argument in `ℂ^p`. -/
  L : Matrix ι' p ℂ
  /-- The matrix of the directions that multiply by a character of `ℂ^p`. -/
  K : Matrix ι' p ℂ
  /-- The matrix of the directions that act on the values, in the small Fock space. -/
  I : Matrix ι' ι ℂ
  /-- The value at `a ∈ ℂ^p`: a bounded map from the large Fock space to the small one. -/
  slice : (p → ℂ) → fockSpace ε' →L[ℂ] fockSpace ε
  /-- Every vector `y` is `L a + I w + K b` with `a`, `w`, `b` given by matrices applied to `y`, so
  that their norms are bounded by a multiple of that of `y`. -/
  exists_decomp :
    ∃ (A : Matrix p ι' ℂ) (W : Matrix ι ι' ℂ) (B : Matrix p ι' ℂ),
      ∀ y : ι' → ℂ, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y
  /-- The Heisenberg operator of `L a' + I w + K b` translates the argument by `a'`, applies the
  operator of `w` to the value and multiplies by the phase `β (2 a + a') b`. -/
  slice_realHeisenbergOp (a a' : p → ℂ) (w : ι → ℂ) (b : p → ℂ) (v : fockSpace ε') :
      slice a (realHeisenbergOp (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
        (realHeisenberg 1).β (2 • a + a') b • realHeisenbergOp w (slice (a + a') v)
  /-- The vacuum is the Gaussian `exp (-|a|²)` times the vacuum of the small space. -/
  slice_vac (a : p → ℂ) : slice a vacVector = Complex.exp (-(star a ⬝ᵥ a)) • vacVector

end MixedFockModel

/-! ## Rapid sections with prescribed values -/

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`, used here). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-! ## First facts on tame local characters -/

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype

attribute [local instance low] Fintype.ofFinite

-- `Type _` lets each declaration fix the universe of `F`: some need `Type`, others stay general.
variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p]

omit [DecidableEq n] [Fintype p] [DecidableEq p] in
/-- Selecting rows of `M` and then multiplying by `N` selects the same rows of `M * N`. -/
@[simp] lemma submatrix_id_mul {c : Type*} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id := rfl

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems at a real place: length and norm bounds, lattice basis, discriminant

The file sets up the objects that connect the analysis at one real place with the filling argument.
`New.Shape.G₁` is the unitary group of a hermitian form made of ϱ hyperbolic planes, a positive
space X₀ with basis κ and a vector z with h(z, z) = −1. The frame is (e₁, …, e_ϱ, z). The Bessel
subgroup `New.Shape.Form.besselS` is generated by the unipotent group 𝖴 = `New.Shape.Form.besselU`
and by `New.Shape.Form.besselH` = U(X₀). `New.frameVector y a` is the image under `y⁻¹` of the
`a`-th frame vector. The file first proves elementary bounds on the length `New.besselLength y`, the
infimum of `‖s * y‖ + 1` over `s` in `besselS`. It then defines the lattice basis, the discriminant
𝗀 and the link, and the structure `New.BesselSystem` listing what is used of a Bessel function W and
its cut W♭. Norms on G₁ are those of the Euclidean norm for which the basis e_a, x_i, z, e*_a is
orthonormal. The frame has n = ϱ + 1 vectors.

## Main definitions and results

* `New.norm_add_one_le_of_mem_frameBox`: `‖y‖` is bounded by the lengths of `y⁻¹ e_a`, `y⁻¹ z` and
  `y⁻¹ e*_a`.
* `New.orthoFrame`, `New.gramSchmidtMatrix`: Gram–Schmidt for the frame. The orthogonal vectors are
  left invariant under `besselS` (`New.orthoFrame_besselS_mul`), and the Bessel length bounds their
  lengths on both sides (`New.norm_orthoFrame_mem_Icc`). The triangular matrix depends continuously
  on the point (`New.continuous_gramSchmidtMatrix`).
* `New.besselLength_le_of_norm_orthoFrame`: conversely, these lengths bound `besselLength y`; the
  proof corrects `y` on the left until the first bound applies. `New.besselLength_le_of_dual` is the
  case of a frame with a bounded triangular dual system.
* `New.besselLatticeBasis`: the basis of the lattice, in which `x_{k₀}` is replaced by
  `v = x_{k₀} / p̄ + z / N`. `New.gram_besselLatticeBasis` gives its Gram matrix, with middle block
  `New.latticeMiddleGram`.
* `New.frameDisc`: the quantity `|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `New.leadingMinor`,
  written `𝗀`. Up to sign it is the Gram determinant of the frame and its image under an isometry
  (`New.det_gram_framePair`).
* `New.IsCutPair`: the L² bounds of W and W♭, the support of W♭, and decay below a common integrable
  majorant (`New.IsDecayMajorant`).

Notions from other files:
* `New.Shape.besselFrame`: The indices of the frame (e₁, …, e_ϱ, z) among the basis indices.
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.

## Relation to the literature

References on Bessel functions and kernels are in `New.Spanning.Bessel.FillingData`; references on
the decay of discrete series coefficients are in `New.Spanning.Bessel.CutTailBound`.
-/

noncomputable section

/-!
## Frame vectors and the Bessel length

Norms of matrices are `L²` operator norms.
-/

section SizeFunction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Matrix.Norms.L2Operator

namespace New

variable {𝔰 : Shape} {y s : 𝔰.G₁} (a : Fin (𝔰.ϱ + 1))

/-- For y in G₁, the infimum of ‖sy‖ + 1 (operator norm) over s in the Bessel subgroup S. -/
def besselLength (y : 𝔰.G₁) : ℝ := ⨅ s : besselS, (‖(s.val * y).val.val‖ + 1)

@[fun_prop]
lemma continuous_frameVector : Continuous fun y : 𝔰.G₁ ↦ frameVector y a := by
  fun_prop [frameVector]

lemma besselLength_le_norm_mul_add_one (hs : s ∈ besselS) :
    besselLength y ≤ ‖(s * y).val.val‖ + 1 :=
  csInf_le ⟨1, Set.forall_mem_range.mpr (by simp)⟩ ⟨⟨s, hs⟩, rfl⟩

/-- The length `besselLength` changes by at most the factor `‖x⁻¹ * y‖` from `x` to `y`. -/
lemma besselLength_le_norm_inv_mul_mul_besselLength (x y : 𝔰.G₁) :
    besselLength y ≤ ‖(x⁻¹ * y).val.val‖ * besselLength x := by
  -- `‖s * y‖ ≤ ‖s * x‖ * ‖x⁻¹ * y‖` and `1 ≤ ‖x⁻¹ * y‖`; then take the infimum over `s`
  have h_bound (s : besselS) :
      besselLength y ≤ ‖(x⁻¹ * y).val.val‖ * (‖(s.val * x).val.val‖ + 1) := by
    grw [besselLength_le_norm_mul_add_one s.property, mul_comm, add_mul, ← norm_mul_le,
      ← U.one_le_norm]
    simp [mul_assoc]
  simpa [besselLength.eq_1 x, Real.mul_iInf_of_nonneg] using le_ciInf h_bound

/-- The length `besselLength y`, the infimum of `‖s * y‖ + 1` (operator norm) over `s` in the Bessel
subgroup `besselS`, is a continuous function of `y` in the unitary group `𝔰.G₁`. -/
@[fun_prop]
lemma continuous_besselLength : Continuous (besselLength : 𝔰.G₁ → ℝ) := by
  -- Squeeze: both bounds below tend to `besselLength y` as `x → y`.
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have h_div_le (x : 𝔰.G₁) : besselLength y / ‖(x⁻¹ * y).val.val‖ ≤ besselLength x :=
    (div_le_iff₀' (Units.norm_pos _)).2 (besselLength_le_norm_inv_mul_mul_besselLength x y)
  have h_lower : ContinuousAt (fun x : 𝔰.G₁ ↦ besselLength y / ‖(x⁻¹ * y).val.val‖) y := by
    fun_prop (disch := simp)
  have h_upper : ContinuousAt (fun x : 𝔰.G₁ ↦ ‖(y⁻¹ * x).val.val‖ * besselLength y) y := by
    fun_prop
  exact Filter.Tendsto.squeeze (by simpa using h_lower.tendsto) (by simpa using h_upper.tendsto)
    h_div_le (besselLength_le_norm_inv_mul_mul_besselLength y)

end New

end SizeFunction

/-!
## Norm bounds from a frame and its dual frame

* `New.realFrameGram_eq_inner`, `New.realFrameGram_mul_of_mem_besselFixer`,
  `New.realFrameGram_eq_frameMatrix_mul`, `New.norm_realFrameGram_le_mul`: the Gram matrix
  `New.realFrameGram` as products of moved frames, its behaviour under `New.Shape.Form.besselU`
  and `New.Shape.Form.besselFixer`, and a bound on its entries.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.WithLp _root_.GRHReadable.Subgroup _root_.Subgroup _root_.CStarRing _root_.InnerProductSpace

variable {𝔰 : Shape} (γ y : 𝔰.G₁) (a b : Fin (𝔰.ϱ + 1)) {M : ℝ}

/-- The Gram matrix `J₁` of the form has operator norm one. -/
@[local simp]
lemma norm_J₁ : ‖𝔰.J₁‖ = 1 := norm_of_mem_unitary IsHermitianInvolution.mem_unitary

/-! ### Gram–Schmidt for the frame -/

/-- The vectors obtained from the frame `y⁻¹ e₁, …, y⁻¹ e_ϱ, y⁻¹ z` by the Gram–Schmidt process for
the Euclidean product; they are pairwise orthogonal and are not normalised. -/
noncomputable def orthoFrame : Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex :=
  gramSchmidt ℂ (frameVector y)

/-- The upper unitriangular matrix of the coefficients of the frame at `y` in the orthogonal
vectors `orthoFrame y`. -/
noncomputable def gramSchmidtMatrix : 𝔰.FrameMatrix :=
  unitriangularMatrix fun p ↦ ⟪orthoFrame y p.1.1, frameVector y p.1.2⟫_ℂ / ‖orthoFrame y p.1.1‖ ^ 2

end New

namespace New

/-!
## Lattice basis, Gram matrix, link and the discriminant 𝗀

The space has the basis `e_a`; `x_i`, `z`; `e*_a` (indices `𝔰.BesselIndex`) and the Gram matrix
`T.splitGram`, which pairs `e_a` with `e*_a` and is `T` on the middle block.

* `New.link`: the relation on `X^⊥/X` defined by an isometry, built from the matrix
  `New.linkMatrix`.
-/

section LinkDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Filling

variable {R : Type*} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ) (N : R)

/-- For a scalar N, the matrix with diagonal 1 at the x_i (i ≠ k₀), 0 at v and −N at z, and entries
−1 at (v, z) and (z, v). If N = p p̄, it is the Gram matrix of X₀ ⊕ Ez in the basis x_i (i ≠ k₀), v,
z, where v = x_{k₀}/p̄ + z/N (`New.gram_besselLatticeBasis`). -/
def latticeMiddleGram : 𝔰.Form R :=
  let c : Matrix 𝔰.κ Unit R := of fun i _ ↦ if i = 𝔰.k₀ then -1 else 0
  (scaleAt 0 𝔰.k₀).fromBlocks c cᵀ (of fun _ _ ↦ -N)

/-- The matrix whose columns are the orthonormal basis vectors x_i of X₀ in the lattice basis (x_i
for i ≠ k₀, v, z), where v = x_{k₀}/p̄ + z/(p p̄). -/
def middleInclusionMatrix : Matrix (𝔰.κ ⊕ Unit) 𝔰.κ R :=
  fromRows (scaleAt (star p.1) 𝔰.k₀) (of fun () j ↦ if j = 𝔰.k₀ then -p⁻¹ else 0)

/-- With the column of z appended, the inclusion matrix `middleInclusionMatrix` from the x_i to the
lattice basis is block lower triangular: `scaleAt p̄ k₀` (diagonal, p̄ at k₀ and 1 elsewhere), `1`,
and the single entry `-p⁻¹` below the diagonal. -/
lemma fromCols_middleInclusionMatrix (p : Rˣ) :
    fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 (1 : Matrix Unit Unit R)) =
      fromBlocks (scaleAt (star (p : R)) 𝔰.k₀) 0
        (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then -(↑p⁻¹ : R) else 0)
        (1 : Matrix Unit Unit R) := by
  ext (i | i) (j | j) <;> simp [middleInclusionMatrix]

omit [StarRing R] in
/-- Two block lower triangular matrices that scale the distinguished coordinate `k₀` of κ by `a`,
`a'` and carry it to the last coordinate by `c`, `c'` multiply to `1` if `a * a' = 1` and
`c * a' + c' = 0`. -/
lemma fromBlocks_scaleAt_mul_eq_one {a a' c c' : R} (ha : a * a' = 1) (hc : c * a' + c' = 0) :
    fromBlocks (scaleAt a 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c else 0)
        (1 : Matrix Unit Unit R) *
      fromBlocks (scaleAt a' 𝔰.k₀) 0 (of fun (_ : Unit) (j : 𝔰.κ) ↦ if j = 𝔰.k₀ then c' else 0)
        (1 : Matrix Unit Unit R) = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply, diagonal, Matrix.one_apply] <;> grind

omit [StarRing R] in
/-- Two matrices that are the identity outside the middle block, where they are inverse to each
other, multiply to `1`. -/
lemma fromBlocks_one_mul_eq_one {X Y : Matrix (𝔰.κ ⊕ Unit) (𝔰.κ ⊕ Unit) R} (hXY : X * Y = 1) :
    fromBlocks 1 0 0 (fromBlocks X 0 0 1) * fromBlocks 1 0 0 (fromBlocks Y 0 0 1) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) := by
  simp [fromBlocks_multiply, hXY]

/-- The invertible matrix whose columns are the lattice basis (e_a; x_i for i ≠ k₀, v, z; e*_a),
v = x_{k₀}/p̄ + z/(p p̄), in the standard basis. -/
def besselLatticeBasis : GL 𝔰.BesselIndex R where
  -- Both matrices are the identity on the `e_a` and `e*_a`; only the middle block is not trivial.
  val :=
    fromBlocks 1 0 0
      (fromBlocks
        (fromBlocks (scaleAt (star p⁻¹.1) 𝔰.k₀) 0
          (of fun _ j ↦ if j = 𝔰.k₀ then ↑(p * star p)⁻¹ else 0) 1)
        0 0 1)
  inv := fromBlocks 1 0 0 (fromBlocks (fromCols (middleInclusionMatrix 𝔰 p) (fromRows 0 1)) 0 0 1)
  val_inv := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_right_comm _ (↑p⁻¹ : R), ← star_mul]
  inv_val := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one 𝔰 (fromBlocks_scaleAt_mul_eq_one 𝔰 ?_ ?_)
    · simp [← star_mul]
    · simp [mul_comm (star (↑p⁻¹ : R))]

variable {𝔰} {T : 𝔰.Form R} (γ : T.G)

/-- For a matrix T on the middle indices (x_i; z), `T.splitGram` is the Gram matrix in the basis
(e_a; x_i, z; e*_a) of the form that is T on the middle block and pairs e_a with e*_a as hyperbolic
planes. Let p be a unit and N = p p̄, and take T = `𝔰.middleGram N` = diag(1, …, 1, −N). The columns
of `besselLatticeBasis 𝔰 p` are the basis in which x_{k₀} is replaced by v = x_{k₀}/p̄ + z/N. Its
Gram matrix has the same shape, with middle block `latticeMiddleGram 𝔰 N`: diagonal 1 at the x_i
(i ≠ k₀), 0 at v and −N at z, entries −1 at (v, z) and (z, v), and zero elsewhere. -/
lemma gram_besselLatticeBasis (p : Rˣ) (N : R) (hN : p * star ↑p = N) :
    (besselLatticeBasis 𝔰 p).valᴴ * (𝔰.middleGram N).splitGram * besselLatticeBasis 𝔰 p =
      (latticeMiddleGram 𝔰 N).splitGram := by
  subst hN
  have h_norm : (p : R) * star ↑p * (star (↑p⁻¹ : R) * ↑p⁻¹) = 1 := by
    grind [p.mul_inv, star_mul, star_one]
  let A : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R :=
    fromBlocks (scaleAt (star (↑p⁻¹ : R)) 𝔰.k₀) 0
      (of fun _ j ↦ if j = 𝔰.k₀ then ↑(p * star p)⁻¹ else 0) 1
  -- Outside the middle block the basis is standard. In it, the entries away from `k₀` agree at
  -- once and those at `k₀` follow from `h_norm`.
  have h_mid : Aᴴ * 𝔰.middleGram ((p : R) * star ↑p) * A =
      latticeMiddleGram 𝔰 ((p : R) * star ↑p) := by
    ext (i | i) (j | j) <;>
      simp [A, Shape.middleGram, latticeMiddleGram, diagonal, fromBlocks_conjTranspose,
        fromBlocks_multiply, Matrix.mul_apply] <;>
      grind [star_star, star_mul, star_one, star_zero] -- uses `h_norm` at the entries of `k₀`
  have h_basis : (besselLatticeBasis 𝔰 p).val = fromBlocks 1 0 0 (fromBlocks A 0 0 1) := rfl
  simp [h_basis, Shape.Form.splitGram, Floors.hyperbolicGram, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, ← h_mid]

/-! ### The Gram determinant of two frames -/

/-! ### The map to pairs of middle coordinates, and the link -/

end LinkDefs

/-!
## Bessel systems: cut pairs, Schur bounds and local bounds

* `New.HasLocalBounds`: local bounds, a system of forms (`New.SieveSystem`) whose top form comes
  from `New.besselOrbitalIntegral`.
-/

section BesselSystem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.RealPlace

variable (𝔰 : Shape)

/-! ### Constants -/

/-- The constant c_G = vol U(k) · (2π^k/(k−1)!) / vol U(k+2ϱ+1), with the volumes `New.volU`. For
k ≥ 1 the middle factor is vol U(k)/vol U(k−1), so that c_G = vol U(k)² / (vol U(k+2ϱ+1) · vol
U(k−1)). -/
def Shape.openCellConst : ℝ := volU 𝔰.k / volU 𝔰.r * sphereDensity 𝔰.k 1

/-- The constant Θ = π^{(2ϱ+1)k}·vol U(k)/vol U(r), with k = |κ| and r the rank of G₁. -/
def Shape.scaledVolumeRatio : ℝ := volU 𝔰.k / volU 𝔰.r * π ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k)

variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] [DecidableEq I] (W : 𝔰.G₁ → EuclideanSpace ℂ I)

/-! ### The scaled length and the bounds at a real place -/

/-- The length `besselLength y` in units of `b ^ (6 n)`, and at least one; here n = ϱ + 1. -/
def scaledBesselLength (y : 𝔰.G₁) (b : ℝ) : ℝ := max 1 (besselLength y / b ^ (6 * 𝔰.n))

/-- The condition that the length `New.besselLength` of y is at most b^(6(ϱ+1)+2). -/
abbrev InCut (y : 𝔰.G₁) (b : ℝ) : Prop := besselLength y ≤ b ^ (6 * 𝔰.n + 2)

/-- The tensor J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dμ(y), with coordinates ∫ W_i(y) conj(W_j(γ⁻¹y)) dμ(y),
for a vector-valued function W on a group G. -/
def besselOrbitalIntegral {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) :
    EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun x ↦ ∫ y : G, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ

/-- Schur's bound: for every integrable φ on G₁, the function γ ↦ ∫ φ(y)W(γy) dy has squared L²
norm on 𝖴∖G₁ (for the measure `New.besselQuotMeasure`) at most D·∫|φ|². -/
def SchurLe (W : 𝔰.G₁ → EuclideanSpace ℂ I) (D : ENNReal) : Prop :=
  ∀ φ : 𝔰.G₁ → ℂ, Integrable φ →
    ∫⁻ γ : 𝔰.G₁, ‖∫ y : 𝔰.G₁, φ y • W (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ D * ∫⁻ y : 𝔰.G₁, ‖φ y‖ₑ ^ 2

/-- There is a family `V w` of continuous vector-valued functions on `G₁`, `w` a word in pairs of
indices, with `V [] = W`, such that (a) each `V w` is a Bessel function of type `rep`: it is
bounded and transforms on the left by a fixed character under 𝖴 and by `rep` under U(κ); (b)
the `V ((a, b) :: w)` are the coefficients of the right derivative of `V w`: if a curve has
`γ' t = γ t * X`, then `(V w ∘ γ)' t = ∑ a b, X a b • V ((a, b) :: w) (γ t)`; (c) if `w` has length
at most `2 (ϱ + 1) ^ 2`, then `V w` satisfies `New.SchurLe` with constant
`B ^ (2 * w.length) * D`. -/
def RealPlace.HasSchurBound (W : 𝔰.G₁ → EuclideanSpace ℂ I)
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (B : ℝ) (D : ENNReal) : Prop :=
  ∃ V : List (𝔰.BesselIndex × 𝔰.BesselIndex) → C(𝔰.G₁, EuclideanSpace ℂ I),
    W = V [] ∧
    ∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
      -- (a) `V w` is a Bessel function
      IsBesselFunction rep (V w) ∧
      -- (b) the chain rule along a curve `γ` with logarithmic derivative `X` at `t`
      (∀ (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
        HasDerivAt (V w ∘ γ)
          (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t)) t) ∧
      -- (c) Schur's bound for short words, at the price of `B ^ 2` for each letter
      (w.length ≤ 2 * 𝔰.n ^ 2 → SchurLe (V w) (ENNReal.ofReal (B ^ (2 * w.length)) * D))

/-- The tensor J(w_p y) of `New.besselOrbitalIntegral` for W, times
√c_G · (|p_ϱ|² − 1)^((k−1)/2) · |I|⁻¹ · ∏_{a<ϱ} |p_a|^(k+1+2(ϱ−a−1)), where k = |κ| and
c_G = `New.Shape.openCellConst`. The Weyl element w_p = `weylElem ϱ p` maps e_a to p_a e*_a and e*_a
to e_a/p̄_a for a < ϱ, and fixes the other basis vectors. -/
def normalizedOrbitalIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  (√𝔰.openCellConst * √(‖(p 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / card I *
      ∏ a ∈ Finset.range 𝔰.ϱ, ‖(p a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) •
    besselOrbitalIntegral volume W (weylElem 𝔰.ϱ p * y)

/-- Local bounds for given forms J_i(p, q) on tuples of nonzero complex numbers, with n = ϱ + 1 and
k = |κ|: (a) J is a system `New.SieveSystem`, in which each J_i (i < n) is the integral of J_(i+1)
over a common entry and the integrals twisted by the character e^(c − c̄) are bounded, with
|J_0| ≤ (1 + b^(−10))/deg, weights `New.headWeight` with exponent n⁶ that vanish unless the products
of the first entries have modulus at most b^(60n²), and decay Θ b^(2000n⁹) ℓ_{k−n⁷}(1/|ξ|), where
Θ = `New.Shape.scaledVolumeRatio` and ℓ_j(r) = r^j min(1, r)⁶ (`New.dampedPower`); (b) if σ fixes
the hyperbolic basis vectors (σ in `floorGroup ϱ`) and the last entries p_ϱ, q_ϱ both equal h(z,
σz), then J_n(p, q) is the inner product of the tensors `New.normalizedOrbitalIntegral` of W and σ
at p and at q. -/
def HasLocalBounds (b : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (deg : ℝ)
    (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop :=
  -- (a) `J` is a system over `ℂ` with the character `wave` and these bounds
  SieveSystem unitOrOne (fun z ↦ z⁻¹.1) 𝔰.ϱ J wave ((1 + b⁻¹ ^ 10) / deg)
    (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6))
    (fun ξ ↦ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ‖⁻¹) ∧
  -- (b) its top form is an inner product of values of `normalizedOrbitalIntegral σ`, if both last
  -- entries are `h(z, σ z)`
  ∀ σ ∈ floorGroup 𝔰.ϱ, ∀ p q : ℕ → ℂˣ,
    realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ →
    q 𝔰.ϱ = p 𝔰.ϱ →
    J 𝔰.n p q = inner ℂ (normalizedOrbitalIntegral σ W p) (normalizedOrbitalIntegral σ W q)

/-- The two functions of a Bessel system: the Bessel function W (`full`) and its cut W♭ (`cut`). -/
inductive FullOrCut
  /-- The Bessel function W itself. -/
  | full
  /-- Its cut W♭. -/
  | cut

/-- `A` bounds the norms of both functions `W t` times a power, growing with `f`, of their scaled
length; the number `a` bounds `A`; and `a` times the integral of `A` over 𝖴∖G₁ is at most
`b ^ (400 r ^ 2)` times the dimension. Here r is the rank of G₁. -/
structure IsDecayMajorant (b : ℝ) (f : ℕ) (W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I))
    (A : 𝔰.G₁ → ENNReal) (a : ENNReal) : Prop where
  /-- The majorant is measurable. -/
  measurable : Measurable A
  /-- The majorant is left invariant under the Bessel subgroup. -/
  fixesLeft : besselS.FixesLeft A
  /-- `‖W t y‖` times the power `3 r ^ 3 f` of the scaled length of `y` is at most `A y`. -/
  pow_mul_enorm_le (t : FullOrCut) (y : 𝔰.G₁) :
    .ofReal (scaledBesselLength y b ^ (3 * 𝔰.r ^ 3 * f)) * ‖W t y‖ₑ ≤ A y
  /-- The majorant is bounded by `a`. -/
  le_bound (y : 𝔰.G₁) : A y ≤ a
  /-- The bound is finite. -/
  bound_ne_top : a ≠ ⊤
  /-- The bound times the integral of the majorant over 𝖴∖G₁ is at most `b ^ (400 r ^ 2)` times
  the dimension. -/
  bound_mul_lintegral_le :
    a * ∫⁻ y : 𝔰.G₁, A y ∂besselQuotMeasure ≤ .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I

/-- A normalised Bessel function and its cut, for the type `rep`: they differ only where the length
exceeds half of `b ^ (6 n + 2)`, are close in L², and decay in the length at a rate given by `f`.
Here n = ϱ + 1 and r is the rank of G₁. -/
structure IsCutPair (b : ℝ) (f : ℕ) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)) : Prop where
  /-- W and W♭ are Bessel functions. -/
  isBesselFunction (t : FullOrCut) : IsBesselFunction rep (W t)
  /-- W is integrable on 𝖴∖G₁. -/
  integrable : Integrable (W .full) besselQuotMeasure
  /-- The squared L²(𝖴∖G₁) norm of W is the dimension of the value space. -/
  lintegral_sq_full_eq : ∫⁻ y : 𝔰.G₁, ‖W .full y‖ₑ ^ 2 ∂besselQuotMeasure = card I
  /-- The squared L²(𝖴∖G₁) norm of W♭ is at most that dimension. -/
  lintegral_sq_cut_le : ∫⁻ y : 𝔰.G₁, ‖W .cut y‖ₑ ^ 2 ∂besselQuotMeasure ≤ card I
  /-- W♭ vanishes off `InCut`. -/
  inCut_of_ne_zero (y : 𝔰.G₁) : W .cut y ≠ 0 → InCut y b
  /-- The squared L²(𝖴∖G₁) distance of W♭ from W is at most `b ^ (-2 r ^ 3 f)` times the
  dimension. -/
  lintegral_sq_sub_le : ∫⁻ y : 𝔰.G₁, ‖W .cut y - W .full y‖ₑ ^ 2 ∂besselQuotMeasure ≤
    .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I
  /-- The cut changes W only where the length exceeds half the radius of `InCut`. -/
  lt_besselLength_of_ne (y : 𝔰.G₁) :
    W .cut y ≠ W .full y → b ^ (6 * 𝔰.n + 2) / 2 < besselLength y
  /-- W and W♭ decay in the length, below a common integrable majorant. -/
  exists_majorant : ∃ (A : 𝔰.G₁ → ENNReal) (a : ENNReal), IsDecayMajorant b f W A a

variable (𝔰)

/-! ### Bessel systems -/

/-- A Bessel system: two continuous functions W (full) and W♭ (cut), given by the field `besselFn`,
from G₁ to π = ℂ^Index, where `Index` is a field, Bessel functions of an irreducible type rep. W
obeys the Schur bounds; W♭ has bounded support modulo the Bessel subgroup `besselS` and local
bounds; together they form a cut pair; and b is at least 8r. The size parameter b sets the radius of
the cut and the constants; f sets the rate of decay in `New.IsCutPair`; r is the rank of G₁. -/
structure BesselSystem (b : ℝ) (f : ℕ) where
  /-- The index set of a basis of the value space π. -/
  Index : Type
  /-- π is finite-dimensional. -/
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  /-- π is not zero. -/
  [nonempty : Nonempty Index]
  /-- The Bessel function W (`.full`) and its cut W♭ (`.cut`), from G₁ to π. -/
  besselFn : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ Index)
  /-- The degree; its inverse scales the constant in `New.RealPlace.HasSchurBound` and the bound of
  J_0 in `New.HasLocalBounds`. -/
  deg : ℝ
  /-- The degree is positive. -/
  deg_pos : 0 < deg
  /-- The type of the Bessel functions W and W♭. -/
  rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup Index ℂ
  /-- W and W♭ form a cut pair: L² bounds, the support of W♭ and decay below a common majorant. -/
  isCutPair : IsCutPair b f rep besselFn
  /-- Every matrix that commutes with all rep(h) is scalar. -/
  irreducible (M : Matrix Index Index ℂ) :
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h).1) → M ∈ range (scalar Index)
  /-- For every P ≥ b^5, W satisfies `New.RealPlace.HasSchurBound` with constants P and
  |Index|/deg. -/
  hasSchurBound : ∀ P ≥ b ^ 5, HasSchurBound (besselFn FullOrCut.full) rep P
    (ENNReal.ofReal deg⁻¹ * card Index)
  /-- The parameter b is at least 8r, with r the rank of G₁. -/
  eight_mul_rank_le : 8 * 𝔰.r ≤ b
  /-- The forms J of the local bounds of W♭. -/
  bandLimit : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ
  /-- W♭ has local bounds. -/
  hasLocalBounds : HasLocalBounds b (besselFn .cut) deg bandLimit

attribute [instance] BesselSystem.fintype BesselSystem.decEq BesselSystem.nonempty

end BesselSystem

end New

end
end GRHReadable
end


