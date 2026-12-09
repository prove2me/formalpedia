-- Prove2me | Definitions.hex_31.hex_93.Def_GRHReadableT015
-- name    : GRHReadableT015
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:24:28.715479+00:00
-- url     : https://prove2.me/theorems/31932664-0309-59e4-8840-6f538d642796
-- title:
--   Definitions bundle GRHReadableT015 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 128 declarations of that development: 17 definitions, 4 inductive types or structures, 5 instances and 102 theorems. The definitions and types are `GRHReadable.New.Cohomology.classOfInvariant`, `GRHReadable.New.DiscreteModule.corestrictH0`, `GRHReadable.New.DiscreteModule.shapiroH2`, `GRHReadable.New.DiscreteModule.shapiroZ1`, `GRHReadable.New.EmbeddedNumberField`, `GRHReadable.New.HCParam.HasLargeGap`, `GRHReadable.New.IsClassOfInvariant`, `GRHReadable.New.IsGramSection`, `GRHReadable.New.IsLocalExtension`, `GRHReadable.New.IsRamificationData`, `GRHReadable.New.IsUniformiser`, `GRHReadable.New.QZChar.comap`, `GRHReadable.New.QZChar.ofZModCocycle`, `GRHReadable.New.cyclicClass`, `GRHReadable.New.gapThreshold`, `GRHReadable.New.ordRat`, `GRHReadable.New.pairMapZ1`, `GRHReadable.New.placeOver`, `GRHReadable.New.skewAddHerm`, `GRHReadable.New.toCorner`, `GRHReadable.New.unitsModule`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Hecke.ClassSums`, `Lib.ClassField.GaloisCohomology.ContinuousCocycles`, `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.GaloisCohomology.ShapiroCorestriction`, `Lib.ClassField.LocalDuality.KummerFiniteness`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.ClassField.Places.GaloisDefs`, `Lib.ClassField.Places.LocalFields`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.ClassField.Places.ValuationSubrings`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.Haar.CayleyChart`, `Lib.DiscreteSeries.Haar.GramCoordinates`, `Lib.DiscreteSeries.Haar.GramPolar`, `Lib.General.Analysis.HolomorphicIntegrals`, `Lib.General.Groups.ProfiniteCharacters`, `Lib.Weil.Construction.HeisenbergModel`, `Lib.Weil.Construction.WeilOperators`.
--
--   **Imports.** It imports the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007`, `GRHReadableT008` and `GRHReadableT009` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT027`, `GRHReadableT028` and `GRHReadableT031`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_35.hex_dd.Def_GRHReadableT006
import Definitions.hex_50.hex_47.Def_GRHReadableT007
import Definitions.hex_8a.hex_89.Def_GRHReadableT008
import Definitions.hex_58.hex_ea.Def_GRHReadableT009

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The additive character, Haar measures and the rational lattice in the adeles

The adeles `New.𝔸` of a number field `E` are one copy of `ℂ` for each infinite place, times the
finite adeles `New.𝔸f`; this is the adele ring when `E` is totally complex. `New.Ô` is the ring of
integral finite adeles. The file defines the standard additive character and the Haar measures
used in Fourier analysis on `New.𝔸`. For a totally complex field `E`, it proves that `E`, embedded
diagonally by `New.toAdele`, is a cocompact lattice of covolume one, and so are vectors and matrices
over `E`. The proof uses a fundamental domain built from a fractional ideal.

## Main definitions and results

* `New.ψf`: the character of the finite adeles that is trivial on `New.Ô` (`New.ψf_eq_one_of_mem`)
  and is `𝐞 (tr a)` on `a ∈ E` (`New.ψf_coe`), where `𝐞 t = exp (2πi t)`. These two properties
  define it, since every finite adele is an element of `E` plus an integral one.
* `New.stdAddChar`: its product with `𝐞 (-∑_w 2 re x_w)`. Here `x_w` is the component of the adele
  at the infinite place `w`.
* `New.volume_Ô`: `volume` on the finite adeles gives `New.Ô` the mass `New.volÔ`. On a completion
  `New.LocField w`, `volume` gives the local integers mass one (`New.volume_LocInt`). On the adeles
  it is the product with Lebesgue measure on each `ℂ`.
* `New.ratAdeles`, `New.ratVectors`, `New.ratMatrices`: the rational points, vectors and matrices.
* `New.HasFundDomain`: a compact set contains a fundamental domain of volume one.
* `New.IsCovolOneLattice`: a discrete cocompact subgroup whose quotient measure has mass one.

Notions from other files:
* `New.LocField`, `New.LocInt`: The completion E_w of E at the finite place w and its ring of
  integers.
* `New.PlaceEmbedding E`: a choice, for each infinite place `w`, of a complex embedding `Φ w` of
  `E` that induces `w`. The map `New.toAdele` uses these embeddings at the infinite places.

## Relation to the literature

For totally complex `E` the file proves a known result: a number field is a discrete subgroup of its
adeles with compact quotient, here with a measure for which the covolume is one.
-/

noncomputable section

/-!
## A fundamental domain for a fractional ideal and its volume

`New.exists_fundDomain_prod` builds a fundamental domain `F ×ˢ O` for a number field `I` acting by
translations on `V × W` (in the applications: infinite part times finite part of adeles), with `F` a
fundamental parallelotope of a fractional ideal, and gives the volume of `F`.
-/

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

variable {E m n f C}

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

open scoped _root_.Classical in
/-- Let `K` be a number field and `φ : K → V` a ring homomorphism. Let `e` be a volume-preserving
ℝ-linear isomorphism from the Minkowski space of `K` to `V` that turns the Minkowski embedding into
`φ`. Then for some `R > 0` the closed ball of radius `R` in `V` times the integral finite adeles
`Ô K` is compact and contains a fundamental domain of volume one (`New.HasFundDomain`) for the map
`K → V × 𝔸f K` given by `φ` and the diagonal embedding into the finite adeles. -/
lemma exists_hasFundDomain {K V : Type*} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V]
    [MeasureSpace V] [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (e : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : K, e (mixedEmbedding K a) = φ a) :
    ∃ R > (0 : ℝ), HasFundDomain (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom
      (closedBall (0 : V) R ×ˢ Ô K) := by
  -- `exists_fundDomain_prod` for the unit ideal gives a bounded `F` of volume `2 ^ (-r₂) √|disc K|`
  -- with `F ×ˢ Ô K` a fundamental domain.
  have h_integral (a : K) : algebraMap K (𝔸f K) a ∈ Ô K ↔
      a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    simp [IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]
  obtain ⟨F, h_meas, h_bounded, h_vol, h_unique⟩ :
      ∃ F : Set V, MeasurableSet F ∧ Bornology.IsBounded F ∧
        volume F = ENNReal.ofReal (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).absNorm *
          (2⁻¹ ^ nrComplexPlaces K * ‖NumberField.discr K‖₊.sqrt) ∧
        ∀ x : V × 𝔸f K, ∃! a : K, (φ a, algebraMap K (𝔸f K) a) + x ∈ F ×ˢ (Ô K : Set (𝔸f K)) :=
    exists_fundDomain_prod (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom (Ô K).toAddSubgroup 1
      h_integral exists_sub_mem_Ô e he h_emb
  obtain ⟨R, hR, h_ball⟩ := h_bounded.subset_closedBall_lt 0 0
  refine ⟨R, hR, (isCompact_closedBall 0 R).prod isCompact_Ô, F ×ˢ Ô K, Set.prod_mono_left h_ball,
    h_meas.prod isOpen_Ô.measurableSet, ?_, h_unique⟩
  -- The mass `volÔ` of `Ô K` is the inverse of the volume of `F`.
  show volume (F ×ˢ (Ô K : Set (𝔸f K))) = 1
  rw [Measure.volume_eq_prod, Measure.prod_prod, h_vol, volume_Ô]
  simp [← ENNReal.toReal_eq_one_iff, volÔ, field, discr_ne_zero]

open scoped _root_.Classical in
/-- Let `E` be a totally complex number field with chosen embeddings at the infinite places. For
some `R > 0`, the closed ball of radius `R` in the infinite part `InfinitePlace E → ℂ` times the
integral finite adeles `Ô E` is compact and contains a fundamental domain of volume one
(`HasFundDomain`) for `E` acting on its adeles through the diagonal embedding `toAdele`. -/
lemma exists_hasFundDomain_toAdele :
    ∃ R > (0 : ℝ), HasFundDomain (toAdele : E →+* 𝔸 E).toAddMonoidHom
      (closedBall (0 : InfinitePlace E → ℂ) R ×ˢ Ô E) := by
  let ⟨e, he, h_emb⟩ := exists_mixedEquiv (E := E)
  exact exists_hasFundDomain (RingHom.pi Φ : E →+* (InfinitePlace E → ℂ)) e he h_emb

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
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

namespace New

open _root_.NumberField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.AddChar _root_.AddChar _root_.FractionalIdeal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety _root_.Algebra _root_.Int _root_.Finset.Int _root_.NumberField.InfinitePlace

variable {E : Type*} [Field E] [NumberField E]

/-! ### The finite character -/

/-- Every value of `ψf E` is `exp (2πi q)` for a rational number `q`. -/
lemma exists_ψf_eq_fourierChar (x : 𝔸f E) : ∃ q : ℚ, ψf E x = Real.fourierChar q := by
  obtain ⟨a, ha⟩ : ∃ a : E, x - a ∈ Ô E := exists_sub_mem_Ô x
  exact ⟨trace ℚ E a, by rw [← ψf_coe, ← div_eq_one, ← map_sub_eq_div, ψf_eq_one_of_mem ha]⟩

/-- A finite adele all of whose multiples are integral is zero. -/
lemma eq_zero_of_forall_mul_integral {a : 𝔸f E} (h_int : ∀ x : 𝔸f E, x * a ∈ Ô E) : a = 0 := by
  -- `a` lies in every neighbourhood `U` of zero: `U` contains some `N * Ô E`, and `N⁻¹ * a ∈ Ô E`
  suffices h_nhds : ∀ U ∈ nhds (0 : 𝔸f E), a ∈ U from pure_le_nhds_iff.1 h_nhds
  intro U hU
  obtain ⟨N, hN, h_sub⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U :=
    mem_nhds_zero_finAdele_iff.1 hU
  obtain ⟨u, hu⟩ : ∃ u : (𝔸f E)ˣ, u = (N : 𝔸f E) := isUnit_natCast_finAdele hN
  have h_mem : (N : 𝔸f E) * (↑u⁻¹ * a) ∈ U := h_sub _ (h_int _)
  rwa [← hu, u.mul_inv_cancel_left] at h_mem

/-- The pairing given by `ψf E`, the finite part of the standard additive character, separates
finite adeles: if `ψf E (t * a) = ψf E (t * b)` for all finite adeles `t`, then `a = b`. -/
lemma eq_of_forall_ψf_mul_eq {a b : 𝔸f E} (hab : ∀ t : 𝔸f E, ψf E (t * a) = ψf E (t * b)) :
    a = b := by
  -- Show that every multiple of `a - b` is integral; write the multiplier as `discr E • c`.
  refine eq_of_sub_eq_zero (eq_zero_of_forall_mul_integral fun x ↦ ?_)
  obtain ⟨c, rfl⟩ : ∃ c : 𝔸f E, (NumberField.discr E : E) • c = x :=
    MulAction.surjective₀ (cast_ne_zero.2 (discr_ne_zero E)) x
  have h_triv : ∀ u ∈ Ô E, ψf E (u * (c * (a - b))) = 1 := fun u _ ↦ by
    rw [← mul_assoc, mul_sub, map_sub_eq_div, hab (u * c), div_self']
  -- so `c * (a - b)` times the discriminant, an element of the different, is integral
  have h_mem : algebraMap E (𝔸f E) (NumberField.discr E : 𝓞 E) * (c * (a - b)) ∈ Ô E :=
    forall_ψf_mul_eq_one_iff.1 h_triv _ (discr_mem_differentIdeal E _)
  simpa [Algebra.smul_def, mul_assoc] using h_mem

variable [IsTotallyComplex E] [PlaceEmbedding E]

/-! ### Norm and trace through the chosen embeddings -/

/-! ### The annihilator of the rational points -/

/-- Let `E` be totally complex, with chosen embeddings `Φ w` at the infinite places `w`.
If `∑ w, 2 * Re (Φ w b * z w)` is rational for every `b` in `E`, then
`z = fun w ↦ Φ w a` for some `a` in `E`. The factor `2` is the one in `New.trace_eq_sum_Φ`. -/
lemma exists_eq_Φ_of_forall_sum_re_rat {z : InfinitePlace E → ℂ}
    (h_trace : ∀ b : E, ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * z w).re = q) :
    ∃ a : E, z = fun w : InfinitePlace E ↦ Φ w a := by
  -- The images under `Φ` of an integral basis `v` form a real basis of the space; let `c` be the
  -- coordinates of `z`. Pairing `z` with the trace-dual basis shows that they are rational.
  let ι : Type _ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let v : Module.Basis ι ℚ E := integralBasis E
  obtain ⟨c, hz⟩ : ∃ c : ι → ℝ, ∀ w : InfinitePlace E, z w = ∑ i : ι, c i * Φ w (v i) := by
    obtain ⟨e, he⟩ : ∃ e : mixedEmbedding.mixedSpace E ≃ₗ[ℝ] (InfinitePlace E → ℂ),
        ∀ x : E, e (mixedEmbedding E x) = fun w : InfinitePlace E ↦ Φ w x :=
      exists_mixedEquiv.imp fun _ ↦ And.right
    let β : Module.Basis ι ℝ (InfinitePlace E → ℂ) := (mixedEmbedding.latticeBasis E).map e
    have hβ (i : ι) (w : InfinitePlace E) : β i w = Φ w (v i) := by simp [β, v, ι, he]
    exact ⟨β.repr z, fun w ↦ by simpa [hβ] using (congrFun (β.sum_repr z) w).symm⟩
  have h_pair (b : E) :
      ∑ w : InfinitePlace E, 2 * (Φ w b * z w).re = ∑ i : ι, c i * trace ℚ E (b * v i) := by
    simp only [hz, trace_eq_sum_Φ, mul_sum, Complex.re_sum, map_mul, mul_left_comm (Φ _ b),
      Complex.re_ofReal_mul, mul_left_comm (2 : ℝ)]
    exact sum_comm
  have h_rat (j : ι) : ∃ q : ℚ, c j = q := by
    have h_coord : ∑ i : ι, c i * trace ℚ E (v.traceDual j * v i) = c j := by simp [apply_ite]
    simpa only [h_pair, h_coord] using h_trace (v.traceDual j)
  choose q hq using h_rat
  exact ⟨∑ i : ι, q i * v i, funext fun w ↦ by simp [hz, hq]⟩

/-- For `E` totally complex, an adele `x` with `ψ (a x) = 1` for all `a` in `E` lies in the diagonal
image `ratAdeles E` of `E`. Here `ψ = stdAddChar E` is the standard additive character. -/
lemma mem_ratAdeles_of_stdAddChar_eq_one {x : 𝔸 E}
    (hx : ∀ a : E, stdAddChar E (toAdele a * x) = 1) :
    x ∈ ratAdeles E := by
  let T (b : E) : ℝ := ∑ w : InfinitePlace E, 2 * (Φ w b * x.1 w).re
  have h_prod (b : E) : Real.fourierChar (-T b) * ψf E (b * x.2) = 1 := by
    simpa [T, stdAddChar_eq_mul_ψf] using hx b
  -- The values of `ψf` are `exp (2πi q)` with `q` rational, so the traces of the infinite part of
  -- `x` against `E` are rational; this makes the infinite part that of some `a` in `E`.
  have h_rat (b : E) : ∃ q : ℚ, T b = q := by
    obtain ⟨q, hq⟩ : ∃ q : ℚ, ψf E (b * x.2) = Real.fourierChar q := exists_ψf_eq_fourierChar _
    obtain ⟨n, hn⟩ : ∃ n : ℤ, -T b + q = n :=
      fourierChar_eq_one_iff.1 (by rw [map_add_eq_mul, ← hq, h_prod])
    exact ⟨q - n, by simp [← hn]⟩
  obtain ⟨a, h_inf⟩ : ∃ a : E, x.1 = fun w ↦ Φ w a := exists_eq_Φ_of_forall_sum_re_rat h_rat
  -- The finite parts need only have the same pairing with every `b` in `E`, which is dense.
  have h_fin (b : E) : ψf E (b * a) = ψf E (b * x.2) := by
    have h_trace : T b = trace ℚ E (b * a) := by simp only [T, h_inf, trace_eq_sum_Φ, map_mul]
    calc ψf E (b * a) = Real.fourierChar (T b) := by rw [← map_mul, ψf_coe, h_trace]
      _ = ψf E (b * x.2) := by rw [← inv_mul_eq_one, ← map_neg_eq_inv, h_prod]
  exact ⟨a, Prod.ext h_inf.symm (eq_of_forall_ψf_mul_eq (denseRange_algebraMap_finAdele.eq h_fin))⟩

/-- For `E` totally complex, the pairing `ψ (u x)` on the adeles given by the standard character
`ψ = stdAddChar E` is nondegenerate: if `ψ (u x) = 1` for all adeles `u`, then `x = 0`. -/
lemma eq_zero_of_forall_stdAddChar_eq_one {x : 𝔸 E} (hx : ∀ u : 𝔸 E, stdAddChar E (u * x) = 1) :
    x = 0 := by
  -- `x` is rational, and testing against the finite adeles shows that its finite part is zero
  obtain ⟨a, rfl⟩ : ∃ a : E, toAdele a = x := mem_ratAdeles_of_stdAddChar_eq_one fun b ↦
    hx (toAdele b)
  have h_fin : (a : 𝔸f E) = 0 := eq_of_forall_ψf_mul_eq fun t ↦ by
    simpa [stdAddChar_eq_mul_ψf] using hx (0, t)
  simpa using h_fin

end New

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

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
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.ClassSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups

For subgroups `Γ`, `K` of a topological group `G`, `New.classSum Γ K f` is the sum of
`f g / #(Γ ∩ g K g⁻¹)` over representatives `g` of `Γ \ G / K`, where
`Γ ∩ g K g⁻¹ = New.classAut Γ K g`. The integral over `Γ \ G` with `vol K = 1` is defined from class
sums as the finite sum `New.classIntegral`, also called the mean (it is an average when `Γ = ⊥` and
`K` is the whole group). No measure theory is used. The mean `New.classIntegral` is used to average
smooth representations over compact subgroups.

## Main definitions and results

* `New.classIntegral`: the class sum at the level `rightStabilizer f ⊓ K`, divided by its index in
  `K`.
* `New.HasFiniteType`: finitely many classes and finite stabilisers, with `K` open and compact.
* `New.classSum_eq_relIndex_smul`: change of level, by double counting.
* `New.classIntegral_eq_classSum_mul`, `New.classIntegral_eq_inv_smul_classSum`: for left
  Γ-invariant f, the mean can be computed at a smaller open level that fixes f, or one whose
  conjugate by some a lies in K and fixes f (then for the right translate of f by a).
* `New.classIntegral_sum`: for smooth left Γ-invariant functions, the mean commutes with finite
  sums, additive maps and right translation.
* `New.compactMean ρ H`: the mean over H. It is invariant under H on both sides
  (`New.apply_compactMean`, `New.compactMean_apply`), projects onto the H-fixed vectors
  (`New.compactMean_mem_levelSpace`, `New.compactMean_eq_self`), and is self-adjoint for an
  invariant scalar product (`New.IsUnitary.compactMean_adjoint`).

Notions from other files:
* `Subgroup.FixesLeft`: `Γ.FixesLeft f` says that `f (γ * g) = f g` for all γ in Γ and g in G.
* `New.levelSpace π K χ`: For a representation π of G, a subgroup K and a character χ of K (by
  default trivial), the submodule of vectors v with π(k)v = χ(k)v for all k in K.

## Relation to the literature

Known result: weighted class sums for a pair (G,K), as in the theory of abstract Hecke operators and
of algebraic modular forms. They make sense for values in any rational vector space, without a Haar
measure. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93; M. Greenberg and
J. Voight, Lattice methods for algebraic modular forms on classical groups, arXiv 1209.2460.
-/

noncomputable section

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

/-!
## Unfolding class sums along an orbit

`New.classSum_card_orbit`: under `New.HasFiniteType`, if `G` acts on a set and `H` is the stabiliser
of a point `e`, the class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for
the preimages of `Γ` and `K` in `H`.
-/

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

/-!
## Sums over coset representatives

`New.sum_mul_out`: for `H` of finite index in `G` and `f` right `H`-invariant, the sum of `f` over
the chosen representatives `q.out` of the cosets `q` equals the sum of `f (a * q.out)`.
-/

/-- A sum over coset representatives of `G ⧸ H` of a right `H`-invariant function does not
change under left translation. -/
lemma New.sum_mul_out {G B : Type*} [Group G] [AddCommMonoid B] (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : G → B) (hf : ∀ᵉ (x : G) (y ∈ H), f (x * y) = f x) (a : G) :
    ∑ q : G ⧸ H, f (a * q.out) = ∑ q : G ⧸ H, f q.out := by
  -- `q ↦ a • q` permutes the cosets, and `(a • q).out = a * q.out * y` for some `y ∈ H`.
  refine Fintype.sum_equiv (MulAction.toPerm a) _ _ fun q ↦ ?_
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul H (a * q.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hy, hf _ _ y.prop]

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vocabulary of Galois theory: places, decomposition, Frobenius elements and inertia

This file sets up the vocabulary of Galois theory used by the cohomology files. A Galois group is an
abstract group `Γ` acting on a field `Ω`, and a place of `Ω` is a valuation subring `A`.
`New.IsFrob A q σ` says that `σ` stabilises `A` and that `σ • x - x ^ q` lies in the maximal ideal
for every `x` in `A`. Inertia is the case `q = 1`.

* `New.IsProGalois`, `New.IsLocalGalois`: `Γ` is the profinite Galois group of `Ω / K`; in the local
  case `Ω` is moreover algebraically closed of characteristic `0`, `Γ` stabilises `A`, and `A ∩ K`
  (`New.valRingBelow`) is a discrete valuation ring with finite residue field.
* `New.decompGroup`, `New.inertiaGroup`, `New.IsFrob`, `New.IsPlaceOver`: decomposition group,
  inertia group, Frobenius elements, and places over a nonzero prime of the ring of integers
  `𝓞 K` of a field `K`.
* `New.IsComplexConj`, `New.cyclotomicChar`, `New.cyclotomicCharIn`: complex conjugations and the
  `l`-adic cyclotomic character.

Notions from Mathlib used in the statements:
* `A : ValuationSubring Ω`: a subring that contains `x` or `x⁻¹` for every nonzero `x`, with its
  valuation `A.valuation`; `A.valuation x ≤ 1` means `x ∈ A`, and `< 1` means `x` lies in the
  maximal ideal.
* `IsGaloisGroup Γ K Ω`: `Γ` acts faithfully on `Ω`, fixing `K`, and the elements of `Ω` fixed by
  `Γ` are those of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

open _root_.NumberField _root_.Pointwise _root_.MulAction _root_.Units _root_.NumberField.Units _root_.MulSemiringAction _root_.ValuationSubring _root_.SetLike

namespace New

variable (O Γ : Type*)
  (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

instance instDiscreteTopologyDiscreteUnits : DiscreteTopology (DiscreteUnits Ω) := ⟨rfl⟩

/-! ### Profinite and local Galois groups -/

/-! ### Frobenius elements, places and inertia -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgClosureΩOfCharZero _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QZ.ofZMod_injective _root_.GRHReadable.New.QZChar.abelianLift_mk _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.card_hom_QZ _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuous cohomology of discrete modules: cocycles, H², cyclic classes, local Artin map

This file builds the part of continuous group cohomology used in this library, using explicit
cochains. It works with a representation `ρ` of a topological group `G` on a discrete `R`-module
`M`, and with discrete modules `New.DiscreteModule R Γ`. It also defines the cyclic class of a
character into `ℚ/ℤ` and an invariant, and the basic objects of local class field theory, where `Γ`
is a Galois group of `Ω` over `K`. It then treats restriction and short exact sequences of discrete
modules, and counts continuous 1-cocycles along exact sequences.

## Main definitions and results

* `New.Z2`, `New.B2`, `New.H2`: continuous 2-cocycles, coboundaries and their quotient.
* `New.QZ`, `New.QZ.carry`, `New.QZChar`: the discrete group `ℚ/ℤ`, the carry of two representatives
  in `[0, 1)`, and continuous characters into `ℚ/ℤ`.
* `New.cyclicClass`: the class of `(g, h) ↦ carry (χ g) (χ h) • w`, additive in `χ` and in `w`.
* `New.IsClassOfInvariant`, `New.Cohomology.classOfInvariant`: the map from `ℚ/ℤ` to `H²(Γ, Ωˣ)`
  normalised on unramified cyclic classes.
* `New.IsLocalArtin`, `New.localArtin`, `New.placeOver`: the local Artin map, defined by duality
  with the cyclic classes `New.cyclicClass`, its version on the completion of a number field at a
  prime, and a chosen place over that prime.
* `New.DiscreteModule R Γ`: a discrete `R`-module with a continuous `R`-linear action of `Γ`.

Notions from other files:
* `New.DiscreteUnits Ω`: the group `Ωˣ` written additively, with the discrete topology;
  `New.unitsRep` is the action of `Γ` on it.
* `New.IsFrob A q σ`: `σ` stabilises `A` and `σ • x ≡ x ^ q` modulo the maximal ideal of `A`;
  `New.inertiaGroup Γ A` is the case `q = 1`.
* `New.IsPlaceOver A v`: the valuation subring `A` of `Ω` lies over the prime `v` of the number
  field `K`: an integer of `K` lies in the maximal ideal of `A` exactly when it lies in `v`.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Local.ArtinMap`,
`Lib.ClassField.Places.LocalFields` and `Lib.ClassField.LocalDuality.CrystallineDuality` for
sources.
-/

noncomputable section

/-!
## Continuous cocycles, H² and compatible pairs

Cochains are functions `G → M` and `G × G → M` (inhomogeneous cochains).

* `New.actionRep`, `New.charRep`: the representation given by a homomorphism into a monoid acting on
  `M`, and the one in which a character `G → Rˣ` acts by scalars.
-/

namespace New

open _root_.Submodule _root_.DistribMulAction

variable {R G M H N : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)
  [Group H] [TopologicalSpace H] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] {ρ' : Representation R H N} (φ : H →ₜ* G) (u : M →ₗ[R] N)
  (h : ∀ (g : H) (m : M), u (ρ (φ g) m) = ρ' g (u m) := by bound)

variable {ρ}

/-! ### Maps induced by a compatible pair -/

/-- For a continuous homomorphism `φ : H →ₜ* G` and an `R`-linear `u : M → N` with
`u (ρ (φ g) m) = ρ' g (u m)` (the hypothesis `h`, proved by `bound` when it is not
given), the additive map `f ↦ u ∘ f ∘ φ` from continuous 1-cocycles of `ρ` to those of `ρ'`. -/
abbrev pairMapZ1 : Z1 ρ →+ Z1 ρ' where
  toFun f := ⟨fun g ↦ u (f.1 (φ.1 g)), f.2.imp (by continuity) (by aesop)⟩
  map_zero' := by bound
  map_add' := by bound

/-! ### Representations given by a homomorphism -/

end New

/-!
## Characters into ℚ/ℤ and the cyclic class of (χ, w)

Symbols in the second cohomology: for a character `χ` and an invariant `w`, the class of the cocycle
`(g, h) ↦ carry (χ g) (χ h) • w`. This class is defined directly by this cocycle; it is the cup
product of `w` with the image `δχ` of `χ` under the connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0`. This
identification is not proved here, and nothing in this file uses it.

* `New.QZ`: the discrete group `ℚ/ℤ`; `New.QZ.fracRep`: the representative in `[0, 1)`.
* `New.QZ.carry`: the integer `fracRep a + fracRep b - fracRep (a + b)` (`New.QZ.cast_carry`), which
  is 0 or 1 since both representatives lie in `[0, 1)`.
-/

section CyclicClass

open _root_.Int _root_.QuotientAddGroup

namespace New

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

/-- For a continuous character `χ : G → ℚ/ℤ` and an invariant `w` of `ρ`, the function
`(g, h) ↦ carry (χ g) (χ h) • w` on `G × G` is a continuous 2-cocycle of `ρ`. -/
lemma carry_smul_mem_Z2 (χ : QZChar G) (w : ρ.invariants) :
    (fun p : G × G ↦ ((χ : G → QZ) p.fst).carry ((χ : G → QZ) p.snd) • (w : M)) ∈ Z2 ρ := by
  have hχ_cont : Continuous (χ : G → QZ) := χ.prop.left
  refine ⟨by fun_prop, fun g h k ↦ ?_⟩
  set f : G → QZ := (χ : G → QZ)
  show (f (g * h)).carry (f k) • (w : M) =
    (f g).carry (f (h * k)) • (w : M) - (f g).carry (f h) • (w : M) +
      ρ g ((f h).carry (f k) • (w : M))
  -- `w` is invariant, so this is the cocycle identity of the carry, times `w`
  have hf_mul (a b : G) : f (a * b) = f a + f b := QZChar.apply_mul χ a b
  have h_carry (a b c : QZ) : (a + b).carry c = a.carry (b + c) - a.carry b + b.carry c := by
    linarith [QZ.carry_add_add_carry a b c]
  have hw_inv : ρ g (w : M) = w := w.prop g
  rw [hf_mul, hf_mul, h_carry, map_zsmul, hw_inv, add_smul, sub_smul]

/-- The class in `H²(G, M)` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, additive in the
continuous character `χ : G → ℚ/ℤ` and in the invariant `w` of `ρ`. -/
def cyclicClass : QZChar G →+ ρ.invariants →+ H2 ρ :=
  AddMonoidHom.mk'
    (fun χ ↦
      AddMonoidHom.mk' (fun w ↦ ⟦⟨fun p ↦ (χ.1 p.1).carry (χ.1 p.2) • w, carry_smul_mem_Z2 ρ χ w⟩⟧)
        (fun w w' ↦ by aesop))
    (fun ⟨χ, hχ_cont, hχ⟩ ⟨ψ, hψ_cont, hψ⟩ ↦ by
      -- the cocycle of `χ + ψ` minus those of `χ` and `ψ` is the coboundary of
      -- `g ↦ -carry (χ g) (ψ g) • w`
      refine AddMonoidHom.ext fun w ↦ (Submodule.Quotient.eq _).mpr
        ⟨fun g ↦ (χ g).carry (ψ g) • -w, by fun_prop, fun g h ↦ ?_⟩
      have hw_inv : ρ g (w : M) = w := w.prop g
      show (χ g + ψ g).carry (χ h + ψ h) • (w : M) -
          ((χ g).carry (χ h) • (w : M) + (ψ g).carry (ψ h) • (w : M)) =
        ρ g ((χ h).carry (ψ h) • -(w : M)) - (χ (g * h)).carry (ψ (g * h)) • -(w : M) +
          (χ g).carry (ψ g) • -(w : M)
      simp only [hχ, hψ, Representation.trivial_apply, map_zsmul, map_neg, hw_inv]
      -- compare the integer coefficients of `w`: add up `χ g + ψ g + χ h + ψ h` in two orders
      match_scalars
      qify
      grind)

end New

end CyclicClass

/-!
## Definitions for local class field theory

`A` is a valuation subring of `Ω`. `A.valuation` is multiplicative and below `1` on the maximal
ideal.

Several objects are chosen by `epsilon` from their characteristic property. `New.DiscreteUnits Ω` is
`Ωˣ` written additively, with the action `New.unitsRep`.
-/

section LocalDefs

open _root_.NumberField _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

namespace New

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ]

/-- `π` is a uniformiser of `K` for `A`: an element `x` of `K` lies in the maximal ideal of `A`
exactly when its valuation is at most that of `π`. Here `valuationVia K A x` is the valuation of
`A` at the image of `x` in `Ω`. -/
def IsUniformiser (π : K) : Prop :=
  ∀ x : K, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

/-! ### Characters as homomorphisms -/

end New

namespace New

variable (Γ K : Type*) {Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (A : ValuationSubring Ω) [TopologicalSpace Γ]

section

variable [IsTopologicalGroup Γ]

/-! ### The order, the class of an invariant and the local Artin map -/

/-- The order normalised on `K`: a chosen additive `f : Ωˣ → ℚ` with `n * f x = a` exactly when
`x ^ n` and `π ^ a` have equal valuation, for every uniformiser `π` of `K` (`New.IsUniformiser`: an
`x : K` lies in the maximal ideal of `A` exactly when its valuation is at most that of `π`);
valuations are those of `A`, taken in `Ω`. It is unspecified if no such map exists; see
`New.valuation_pow_eq_iff_mul_ordRat_eq_of_exists`. -/
def ordRat : DiscreteUnits Ω →+ ℚ :=
  Classical.epsilon fun f : DiscreteUnits Ω →+ ℚ ↦
    ∀ π : Kˣ, IsUniformiser A (π : K) → ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
      A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

/-- The defining property of `New.ordRat` (`x ^ n` and `π ^ a` have equal valuation in `A` exactly
when `n * ordRat K A x = a`, for each uniformiser `π`) holds as soon as some additive map has it. -/
lemma valuation_pow_eq_iff_mul_ordRat_eq_of_exists
    (h_exists : ∃ f : DiscreteUnits Ω →+ ℚ, ∀ π : Kˣ, IsUniformiser A (π : K) →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a)
    (π : Kˣ) (hπ : IsUniformiser A (π : K)) (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * ordRat K A x = a :=
  Classical.epsilon_spec h_exists π hπ x n a

/-- The property that a map `b : ℚ/ℤ → H²(Γ, Ωˣ)` sends `r` to the class of invariant `r`. First,
`b` is injective. Second, let the continuous character `χ : Γ → ℚ/ℤ` vanish on the inertia group
of `A`, let `φ` be a Frobenius element for `q = residueCard K A`, the number of elements of the
residue field, and let the invariant `w` of `Ωˣ` have normalised order `ordRat K A w = n`; then
`cyclicClass unitsRep χ w = n • b (χ φ)`. -/
def IsClassOfInvariant (b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω))) : Prop :=
  Function.Injective b ∧
  ∀ χ : QZChar Γ,
    (∀ g ∈ inertiaGroup Γ A, (χ : Γ → QZ) g = 0) →
    ∀ φ : Γ, IsFrob A (residueCard K A) φ →
    ∀ (w : (unitsRep (Γ := Γ) (Ω := Ω)).invariants) (n : ℤ),
      ordRat K A (w : DiscreteUnits Ω) = n →
      cyclicClass unitsRep χ w = n • b ((χ : Γ → QZ) φ)

/-- A chosen additive map `ℚ/ℤ → H²(Γ, Ωˣ)` with the property `New.IsClassOfInvariant`; when such a
map exists, it sends `r` to the class of invariant `r`. See
`New.Cohomology.isClassOfInvariant_classOfInvariant_of_exists`, and for local fields
`New.IsLocalGalois.isClassOfInvariant_classOfInvariant`. -/
def Cohomology.classOfInvariant : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)) :=
  Classical.epsilon (IsClassOfInvariant Γ K A)

omit [IsTopologicalGroup Γ] in
/-- `New.Cohomology.classOfInvariant` has the property `New.IsClassOfInvariant` as soon as some map
has it. -/
lemma Cohomology.isClassOfInvariant_classOfInvariant_of_exists
    (h_exists : ∃ b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)), IsClassOfInvariant Γ K A b) :
    IsClassOfInvariant Γ K A (Cohomology.classOfInvariant Γ K A) :=
  Classical.epsilon_spec h_exists

end

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-! ### The local Artin map at a prime of a number field -/

/-- For a finite prime `v` of the number field `K`, a chosen valuation subring of `New.Ω` (the
algebraic closure of `ℚ`) lying over `v`. It does lie over `v`
(`New.FinPlace.isPlaceOver_placeOver`). -/
def placeOver [Algebra K New.Ω] : ClosurePlace := Classical.epsilon fun A ↦ IsPlaceOver A v

omit [NumberField K] in
/-- `New.placeOver v` lies over `v`, provided some valuation subring of `New.Ω` does. -/
lemma isPlaceOver_placeOver_of_exists [Algebra K New.Ω]
    (h_exists : ∃ B : ClosurePlace, IsPlaceOver B v) :
    IsPlaceOver (placeOver v) v :=
  Classical.epsilon_spec h_exists

end New

end LocalDefs

/-!
## Discrete modules: restriction, short exact sequences, functions on a finite quotient

* `New.DiscreteModule.restrictAlong`, `New.DiscreteModule.restrictTo`: restriction along a
  continuous homomorphism, and to a subgroup.
* `New.DiscreteModule.submodule`, `New.DiscreteModule.quotient`: a stable submodule, and the
  quotient by it.
* `New.DiscreteModule.funModule`: the functions from the finite quotient `Γ ⧸ U` to `A`, with `g`
  sending `f` to `x ↦ g (f (g⁻¹ • x))`. The maps `New.DiscreteModule.const` go into it and
  `New.DiscreteModule.sum` out of it.
-/

namespace New.DiscreteModule

/-! ### Morphisms, cohomology and restriction -/

/-! ### Short exact sequences -/

end New.DiscreteModule

/-!
## Counting continuous 1-cocycles along exact sequences

* `New.DiscreteModule.Hom.mapZ1`: the map on continuous 1-cocycles given by an equivariant map.
* `New.DiscreteModule.card_eq_mul_of_exact`: for an exact sequence of groups `0 → A → B → C`, a
  subgroup `W` of `B` has as many elements as its preimage in `A` times its image in `C`.
* `New.DiscreteModule.Hom.card_eq_card_comap_mul_card_map`: the same count for a group `W` of
  continuous 1-cocycles of `N`, along `0 → Z¹(M) → Z¹(N) → Z¹(P)` for `0 → M → N → P` exact.

Cardinalities are `Nat.card`, which is `0` on infinite types.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.ProfiniteCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℚ/ℤ, characters of profinite groups, and extension of homomorphisms

`New.QZ` is `ℚ/ℤ` with the discrete topology, and a character of a profinite group `G`
(`New.QZChar G`) is a continuous homomorphism `G → ℚ/ℤ`. The file first proves elementary facts:
the exponential embedding of `ℚ/ℤ` into `ℂˣ`, the embedding of `ZMod n` into `ℚ/ℤ`, extension of
homomorphisms into divisible groups, and equality of the orders of a finite abelian group and its
dual. It then shows that characters separate points of the topological abelianisation of `G`, and
that additive maps from characters to `ℚ/ℤ` are evaluations at its points; these facts are used to
build Artin maps from their values on characters. `New.QZChar.abelianLift χ` denotes the map
induced by `χ` on the abelianisation, with values written multiplicatively.

## Main definitions and results

* `New.QZ.exists_extend`: for abelian groups, homomorphisms to a divisible group extend along any
  homomorphism whose kernel they kill.
* `New.card_hom_QZ`: a finite abelian group and its dual have the same order.
* `New.QZChar.mem_of_forall_abelianLift`, `New.QZChar.abelianization_ext`: characters separate a
  point from a closed subgroup of the abelianisation, and hence separate points.
* `New.QZChar.exists_hom_abelianLift_eq`: every additive map from characters to `ℚ/ℤ` is evaluation
  at a point of the abelianisation, in a form that is multiplicative in a parameter.
* `New.QZChar.continuous_iff_forall_isOpen_ker_comp`: a homomorphism from a commutative topological
  group to the abelianisation is continuous exactly when its composite with each character has open
  kernel.
* `New.exists_monoidHom_extend`, deduced from `New.QZ.exists_extend`: a homomorphism
  `θ` from a commutative group into a divisible commutative group, trivial on the preimage of a
  subgroup `H` under a homomorphism `f` of commutative groups, factors through `f` by a homomorphism
  trivial on `H`.

Notions from other files:
* `New.Z1 ρ`: the continuous 1-cocycles of `ρ`, that is the continuous `f : G → M` with
  `f (g h) = f g + ρ g (f h)`; `New.QZChar G` is the case of the trivial action on `ℚ/ℤ`.
* `New.QZChar.toHom χ`: the character `χ` as a group homomorphism to `ℚ/ℤ` written
  multiplicatively; `New.QZChar.ker χ` is its kernel.
-/

noncomputable section

/-! ## ℚ/ℤ, embeddings of ZMod n and duals of finite abelian groups -/

section RatModInt

open _root_.GRHReadable.Nat _root_.Nat _root_.Function _root_.QuotientAddGroup _root_.AddCircle _root_.CharacterModule _root_.ZMod _root_.NeZero _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.AddMonoid

variable {n : ℕ}
  {G H A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

 namespace New

variable (A) [Finite A]

/-! ### Duals of finite abelian groups -/

instance instFiniteAddMonoidHomQZ : Finite (A →+ QZ) := finite_of_card_ne_zero (by simp [ne])

end New

end RatModInt

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fact _root_.QuotientGroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.New.QZ _root_.DFunLike

variable {G C : Type*} [Group G] [CommGroup C] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

/-- The additive map sending a continuous 1-cocycle of `G` with values in `ℤ/n` (trivial action)
to the character `G → ℚ/ℤ` obtained by composing with the embedding `ofZMod n`. -/
noncomputable abbrev ofZModCocycle (n : ℕ) [NeZero n] :
    Z1 (Representation.trivial ℤ G (ZMod n)) →+ QZChar G :=
  pairMapZ1 (ContinuousMonoidHom.id G) (ofZMod n).toIntLinearMap

instance instFactIsOpenKerMultiplicativeQZToHom (χ : QZChar G) : Fact (toHom χ).ker.IsOpen :=
  ⟨(continuous_val χ).isOpen_preimage {0} (isOpen_discrete _)⟩

omit [IsTopologicalGroup G] in
/-- The kernel of a character `χ : G → ℚ/ℤ` is open. -/
lemma isOpen_ker (χ : QZChar G) : (ker χ).IsOpen := out

/-! ### Duality for profinite groups -/

end QZChar

end New

/-! ## Extension of homomorphisms into a divisible group -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ShapiroCorestriction
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shapiro's lemma, corestriction and reduction of H² statements to steps of prime index

Let `Γ` be a compact group, `U` an open subgroup and `M` a discrete `Γ`-module. `M.restrictTo U` is
`M` as a `U`-module, and `M.resH2 U` is restriction `H²(Γ, M) → H²(U, M)`. `M.funModule U` is the
module of functions `Γ ⧸ U → M` with `(g F) x = g (F (g⁻¹ x))`. The file proves the parts of
Shapiro's lemma that are needed, the norm from `U` on invariants with a projection formula for the
symbols `(χ, w)`, and the fact that a class in `H²` that dies on `U` is killed by `[Γ : U]`.

## Main definitions and results

* `New.DiscreteModule.shapiroZ1`, `New.DiscreteModule.shapiroH2`: restrict a cocycle to `U` and
  evaluate it at the coset `U`.
* `New.DiscreteModule.shapiro_H0`, `New.DiscreteModule.shapiro_H1`,
  `New.DiscreteModule.shapiroH2_injective`: the parts of Shapiro's lemma that are used. In degree
  zero, every `Γ`-invariant function is `x ↦ x.out y` for some `U`-invariant `y`. In degree one, a
  cocycle whose image is a coboundary is itself a coboundary. In degree two, the map is injective.
* `New.DiscreteModule.corestrictH0`: the norm from `U`.
  `New.DiscreteModule.cyclicClass_corestrictH0` gives the projection formula: if `α` restricts on
  `U` to `(χ|U, w)`, then `(χ, N w)` is `[Γ : U] α`.
* `New.DiscreteModule.mem_of_prime_step`: a class `α` in `H²(Γ, M)` lies in a subgroup `S` if it
  dies on an open normal subgroup `W` and the vanishing of `α - s` (some `s ∈ S`) can be lifted
  through normal steps of prime index. The proof climbs a chain of `l`-subgroups of a finite
  quotient `Γ ⧸ W`, as in Sylow's theorem.
* `New.DiscreteModule.HoldsCorestrictions`: a group of cocycles of `Γ` contains the coboundaries and
  corestrictions of a given group of cocycles of an open subgroup `U`; it is used in local duality.

Notions from other files:
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(G,M) of a continuous character χ: G → ℚ/ℤ
  (`New.QZChar`) and an invariant w. It is the class of (g,h) ↦ carry(χ(g), χ(h))·w.
* `New.H2`: Continuous cohomology H²(G,M): continuous 2-cocycles of ρ modulo coboundaries of
  continuous 1-cochains.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses` for sources.
-/

noncomputable section

/-!
## Shapiro's lemma, norms and corestriction for open subgroups

Corestriction on `H²` is not defined as a map. `New.DiscreteModule.mapH2_sum_eq_index_smul`
expresses corestriction after restriction through a class `β` with values in the functions
`Γ ⧸ U → M`. This class is summed over the cosets by `New.DiscreteModule.sum`.
-/

section Corestriction

open _root_.QuotientGroup _root_.MulAction _root_.Function _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Fintype

variable {R Γ : Type} {H : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group H] {M : New.DiscreteModule R Γ} [CompactSpace Γ] (U : OpenSubgroup Γ) [TopologicalSpace H]
  (φ : H →ₜ* Γ)

/-- For a continuous homomorphism φ: H → Γ, the additive map from continuous ℚ/ℤ-valued
characters of Γ to those of H, χ ↦ χ∘φ. -/
def New.QZChar.comap : QZChar Γ →+ QZChar H := pairMapZ1 φ LinearMap.id

/-- An open normal subgroup `U` of the compact group `Γ` with cyclic quotient is the kernel of a
continuous character `Γ → ℚ/ℤ`. -/
lemma New.QZChar.exists_ker_eq_of_isCyclic [U.Normal] (h_cyclic : IsCyclic (Γ ⧸ U.toSubgroup)) :
    ∃ χ : ↥(QZChar Γ), ker χ = U.toSubgroup := by
  -- Compose `Γ → Γ ⧸ U`, an isomorphism with `ZMod n` for `n = [Γ : U]`, and the embedding of
  -- `ZMod n` in `ℚ/ℤ`.
  let f : Γ → ZMod (Nat.card (Γ ⧸ U.toSubgroup)) := fun g ↦
    ((zmodCyclicMulEquiv h_cyclic).symm (g : Γ ⧸ U.toSubgroup)).toAdd
  have hf_cont : Continuous f := by fun_prop
  have hf_cocycle : ∀ g k : Γ, f (g * k) =
      f g + Representation.trivial ℤ Γ (ZMod (Nat.card (Γ ⧸ U.toSubgroup))) g (f k) := by
    simp [f]
  refine ⟨ofZModCocycle _ ⟨f, hf_cont, hf_cocycle⟩, Subgroup.ext fun g ↦ ?_⟩
  have hf_eq_zero : f g = 0 ↔ g ∈ U.toSubgroup := by simp [f, MulEquiv.symm_apply_eq]
  -- The character sends `g` to the image of `f g` in `ℚ/ℤ`, which vanishes exactly when `f g` does.
  show QZ.ofZMod (Nat.card (Γ ⧸ U.toSubgroup)) (f g) = 0 ↔ g ∈ U.toSubgroup
  exact (map_eq_zero_iff _ QZ.ofZMod_injective).trans hf_eq_zero

namespace New.DiscreteModule

/-! ### The Shapiro maps and the norm -/

/-- An element `u` of `U` fixes the coset `U`, so acting by `u` on a function `F : Γ ⧸ U → M`
and evaluating at the coset `U` gives `u` acting on the value `F U`. -/
lemma funModule_apply_one (u : U.toSubgroup) (F : (M.funModule U).V) :
    (M.funModule U).ρ u F ⟦1⟧ = (M.restrictTo U).ρ u (F ⟦1⟧) := by
  -- Both sides are `u` applied to a value of `F`; the arguments agree as `u⁻¹` fixes the coset `U`.
  refine congrArg (_ ∘ F) ?_
  simp [QuotientGroup.eq]

/-- The Shapiro map on continuous 1-cocycles, Z¹(Γ, Fun(Γ/U, M)) → Z¹(U, M): restrict to U and
evaluate at the trivial coset. -/
abbrev shapiroZ1 : ↥(Z1 (M.funModule U).ρ) →+ ↥(Z1 (M.restrictTo U).ρ) :=
  pairMapZ1 (ρ := (M.funModule U).ρ) (subgroupIncl U.1) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

/-- The linear map H²(Γ, Fun(Γ/U,M)) → H²(U,M) given by restriction to U followed by evaluation
at the identity coset. -/
abbrev shapiroH2 : New.H2 (M.funModule U).ρ →ₗ[R] New.H2 (M.restrictTo U).ρ :=
  pairMapH2 (ρ := (M.funModule U).ρ) (subgroupIncl U.1) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

/-- The norm of a U-invariant y of M: the sum of g·y over the cosets gU in Γ/U. -/
abbrev corestrictH0 (y : (M.restrictTo U).H0) : M.V := M.sum U fun x ↦ M.ρ x.out y

/-! ### Shapiro's lemma -/

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A section of `Γ → Γ ⧸ U` adapted to `U`: for `U` open in `Γ` there is `s : Γ ⧸ U → Γ` that
sends the coset `U` to `1` (first clause), with `s x` in the coset `x` (second clause), and with
`(s x)⁻¹ g s (g⁻¹ x) ∈ U` for all `x` and `g` (third clause). -/
lemma exists_coset_section :
    ∃ s : Γ ⧸ U.toSubgroup → Γ,
      (∀ g ∈ U.toSubgroup, s g = 1) ∧
      (∀ x : Γ ⧸ (U : Subgroup Γ), (s x)⁻¹ • x = ⟦1⟧) ∧
      ∀ (x : Γ ⧸ (U : Subgroup Γ)) (g : Γ), (s x)⁻¹ * g * s (g⁻¹ • x) ∈ U.toSubgroup := by
  -- Correct the chosen representatives by the inverse of the representative of `U`. Membership in
  -- `U` is tested as fixing the coset `U`.
  -- (`stabilizer_quotient` is removed from the simp set so that it does not undo the rewrite.)
  refine ⟨fun x ↦ x.out * (mk 1 : Γ ⧸ U.toSubgroup).out⁻¹, ?_⟩
  simp +contextual [← eq_inv_smul_iff, ← SetLike.ext_iff.mp (stabilizer_quotient U.toSubgroup),
    mul_smul, -stabilizer_quotient]

/-- Shapiro's lemma in degree zero. A `Γ`-invariant element `F` of the module of functions
`Γ ⧸ U → M` (an equivariant function) is `x ↦ x.out y` for some `U`-invariant `y` in `M`, where
`x.out` is the chosen representative of the coset `x`. This is the function summed in the norm
`New.DiscreteModule.corestrictH0`, so the sum of `F` is the norm of `y`. -/
lemma shapiro_H0 (F : (M.funModule U).H0) :
    ∃ y : (M.restrictTo U).H0, (fun x : Γ ⧸ U.toSubgroup ↦ M.ρ x.out y) = F.val := by
  -- Take for `y` the value of `F` at the coset `U`.
  have h_inv (g : Γ) : (M.funModule U).ρ g F.val = F.val := F.prop g
  refine ⟨⟨F.val ⟦1⟧, fun u ↦ ?_⟩, funext fun x ↦ ?_⟩
  · rw [← funModule_apply_one, h_inv]
  · -- `F x = F (x.out • U) = x.out • F U`, by the invariance of `F` under `x.out`.
    have h_at : M.ρ x.out (F.val (x.out⁻¹ • x)) = F.val x := congrFun (h_inv x.out) x
    simpa [← Quotient.mk_smul_out] using h_at

/-- Shapiro's lemma in degree one, injectivity. If the restriction to `U` of a 1-cocycle `F` with
values in the functions `Γ ⧸ U → M`, evaluated at the coset `U`, is the coboundary of `m`, then
`F` is a coboundary. -/
lemma shapiro_H1 (F : Z1 (M.funModule U).ρ) (m : M.V)
    (h_cob : ∀ u : U.toSubgroup, F.val u ⟦1⟧ = M.ρ u m - m) :
    ∃ n : (M.funModule U).V, ∀ g : Γ, F.val g = ρ (M.funModule U) g n - n := by
  -- Put `n (g U) = g m - F g (g U)`; the hypothesis makes this independent of the representative.
  have h_cocycle (g k : Γ) : F.val (g * k) = F.val g + (M.funModule U).ρ g (F.val k) :=
    F.prop.right g k
  have h_well (g : Γ) (u : U.toSubgroup) :
      M.ρ (g * u) m - F.val (g * u) ↑(g * u) = M.ρ g m - F.val g g := by
    simp [h_cocycle, mk_mul_of_mem g u.prop, h_cob u, ← sub_sub]
  refine ⟨Quotient.lift (fun g : Γ ↦ M.ρ g m - F.val g g) ?_, fun g ↦ funext fun x ↦ ?_⟩
  · rintro _ g ⟨u, rfl⟩
    exact h_well g ⟨_, u.prop⟩
  · -- Every coset is `g * k U`.
    obtain ⟨k, rfl⟩ := (mk_surjective.comp (mul_left_surjective g)) x
    simp [h_cocycle]

/-- Shapiro's lemma in degree two, injectivity: for U open in the compact group Γ, the map
H²(Γ, Fun(Γ/U, M)) → H²(U, M), restriction followed by evaluation at the trivial coset, is
injective. -/
lemma shapiroH2_injective : Injective (M.shapiroH2 U) := by
  -- With a section `s` of `Γ → Γ ⧸ U`, let `t x g = (s x)⁻¹ * g * s (g⁻¹ • x)` in `U`. If the
  -- image of the cocycle `F` is the coboundary of `c`, then `F` is the coboundary of `b` below.
  obtain ⟨s, -, hs_inv, hs_mem⟩ := exists_coset_section U
  let t (x : Γ ⧸ U.toSubgroup) (g : Γ) : U := ⟨(s x)⁻¹ * g * s (g⁻¹ • x), hs_mem x g⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨F, hF_cont, h_cocycle⟩ h_zero
  obtain ⟨c, hc_cont, hc : ∀ a b : U, F (a, b) ⟦1⟧ = M.ρ a (c b) - c (a * b) + c a⟩ :=
    (QuotientAddGroup.eq_zero_iff _).mp h_zero
  let b (g : Γ) (x : Γ ⧸ U.toSubgroup) : M :=
    M.ρ (s x) (c (t x g)) - F (s x, t x g) x + F (g, s (g⁻¹ • x)) x
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, by fun_prop, fun g k ↦ funext fun x ↦ ?_⟩
  show F (g, k) x = M.ρ g (b k (g⁻¹ • x)) - b (g * k) x + b g x
  -- Three instances of the cocycle identity, evaluated at `x`.
  have h_cocycle_at (p q r : Γ) :
      F (p * q, r) x = F (p, q * r) x - F (p, q) x + M.ρ p (F (q, r) (p⁻¹ • x)) :=
    congrFun (h_cocycle p q r) x
  -- The identities of `s` and `t` that make the terms match.
  have h_t_mul : (t x g : Γ) * t (g⁻¹ • x) k = t x (g * k) := by simp [t, mul_assoc, mul_smul]
  have h_st (y : Γ ⧸ U.toSubgroup) (h : Γ) : s y * t y h = h * s (h⁻¹ • y) := by
    simp [t, mul_assoc]
  have h_ρ_st (v : M.V) : M.ρ (s x) (M.ρ (t x g) v) = M.ρ g (M.ρ (s (g⁻¹ • x)) v) := by
    simpa using congrArg (fun γ : Γ ↦ M.ρ γ v) (h_st x g)
  -- The value of `F (t x g, t (g⁻¹ • x) k)` at the coset `(s x)⁻¹ • x`, which is `U`, from `hc`.
  have hc_at : F (t x g, t (g⁻¹ • x) k) ((s x)⁻¹ • x) =
      M.ρ (t x g) (c (t (g⁻¹ • x) k)) - c (t x (g * k)) + c (t x g) := by
    rw [hs_inv, hc, (Subtype.ext h_t_mul : t x g * t (g⁻¹ • x) k = t x (g * k))]
  linear_combination (norm := skip) h_cocycle_at g k (s (k⁻¹ • g⁻¹ • x)) +
    h_cocycle_at (s x) (t x g) (t (g⁻¹ • x) k) - h_cocycle_at g (s (g⁻¹ • x)) (t (g⁻¹ • x) k)
  -- Unfold `b` and rewrite by these identities; then all terms cancel.
  simp only [b, hc_at, h_ρ_st, h_st, h_t_mul, map_sub, map_add, mul_inv_rev, mul_smul]
  abel

/-! ### Corestriction and restriction of classes in `H²` -/

lemma index_smul_eq_sum_const (m : M.V) : U.index • m = M.sum U fun _ : Γ ⧸ U.toSubgroup ↦ m := by
  simp [sum, card_eq_nat_card, Subgroup.index_eq_card]

/-- Corestriction after restriction is multiplication by the index. If `β` is a class with values
in the functions `Γ ⧸ U → M` whose Shapiro image is the restriction of `α` to `U`, then summing
`β` over the cosets gives `[Γ : U] α`. -/
lemma mapH2_sum_eq_index_smul (β : New.H2 (M.funModule U).ρ) (α : M.H2) :
    M.resH2 U α = M.shapiroH2 U β → (M.sum U).mapH2 β = U.index • α := by
  refine α.ind' fun x h_res ↦ ?_
  -- The restriction of the class of `x` is the Shapiro image of `x` with values in the constant
  -- functions, so by Shapiro's lemma `β` is that class.
  have h_shapiro : M.shapiroH2 U ((M.const U).mapH2 ⟦x⟧) = M.shapiroH2 U β := h_res
  obtain rfl : (M.const U).mapH2 ⟦x⟧ = β := shapiroH2_injective U h_shapiro
  -- Summing a constant function multiplies by the index.
  refine (congrArg (Quotient.mk _) ?_).symm
  ext p
  show U.index • x.val p = M.sum U fun _ : Γ ⧸ U.toSubgroup ↦ x.val p
  exact index_smul_eq_sum_const U (x.val p)

/-- The projection formula for symbols. Suppose `v` is the norm of the `U`-invariant `w`, and the
restriction of `α` to `U` is `(χ|U, w)`. Here `χ|U` is `QZChar.comap (subgroupIncl U) χ`, `χ`
composed with the inclusion `U → Γ`, and `H0` denotes invariants. Then `(χ, v)` is `[Γ : U] α`. -/
lemma cyclicClass_corestrictH0 (χ : ↥(QZChar Γ))
    (w : ↥(M.restrictTo U).H0) {v : M.H0} (h_norm : M.corestrictH0 U w = v) (α : M.H2)
    (h_res : M.resH2 U α = cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) w) :
    cyclicClass M.ρ χ v = U.index • α := by
  -- Since `w` is `U`-invariant, `g w` depends only on the coset `gU`.
  have h_out (g : Γ) : M.ρ (g : Γ ⧸ U.toSubgroup).out w = M.ρ g w := by
    obtain ⟨u, hu⟩ := mk_out_eq_mul U.toSubgroup g
    simp [hu, show M.ρ u w = w from w.prop u]
  -- Apply `mapH2_sum_eq_index_smul` to the symbol of `χ` and the invariant function `F : gU ↦ g w`.
  let F : (M.funModule U.toSubgroup).H0 := ⟨fun x : Γ ⧸ U.toSubgroup ↦ M.ρ x.out w,
    by simp [funext_iff, forall_mk, h_out]⟩
  -- The value of `F` at the coset `U` is `w`.
  have h_value : cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) w =
      M.shapiroH2 U (cyclicClass (M.funModule U).ρ χ F) := by
    have h_F_one : F.val ⟦1⟧ = (w : M.V) := by simpa using h_out 1
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun p ↦ ?_))
    -- Both sides are `carry (χ u, χ u') •` a value: `w` on the left, `F` at the coset `U` on the
    -- right (the Shapiro image evaluates there).
    show (χ.val p.fst).carry (χ.val p.snd) • (w : M.V) =
      (χ.val p.fst).carry (χ.val p.snd) • F.val ⟦1⟧
    rw [h_F_one]
  -- The sum of the values of `F` is the norm of `w`, which is `v`.
  have h_sum : cyclicClass M.ρ χ v = (M.sum U).mapH2 (cyclicClass (M.funModule U).ρ χ F) := by
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun p ↦ ?_))
    simp [F, show M.sum U.toSubgroup (fun x ↦ M.ρ x.out w) = v from h_norm]
  rw [h_sum, mapH2_sum_eq_index_smul U _ α (h_res.trans h_value)]

/-- For Γ compact and U an open subgroup, a class in H²(Γ, M) whose restriction to U vanishes is
killed by the index [Γ : U]. -/
lemma index_smul_eq_zero_of_resH2 {x : M.H2} : M.resH2 U x = 0 → U.index • x = 0 := by
  intro h_res
  rw [← mapH2_sum_eq_index_smul U 0 x (by rw [h_res, map_zero]), map_zero]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- Let `w = k • r` be a `Γ`-invariant element of `M`, and `U` a subgroup of `Γ` that fixes `r`
and on which `k • χ` vanishes. Then the class `(χ, w) = δχ ∪ w` in `H²(Γ, M)` restricts to zero
on `U`. -/
lemma resH2_cyclicClass_eq_zero_of_nsmul_eq {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V}
    {U : Subgroup Γ} {w : M.H0} (h_w : k • r = ↑w) (h_fix : ∀ g : U, M.ρ g r = r)
    (h_kχ : ∀ g : U, k • χ.val g = 0) : M.resH2 U (cyclicClass M.ρ χ w) = 0 := by
  obtain ⟨w, hw_inv⟩ := w
  obtain rfl : k • r = w := h_w
  -- On `U` the element `r` is itself invariant, and the restricted character is killed by `k`.
  let r' : (M.restrictTo U).H0 := ⟨r, h_fix⟩
  have hχ : k • QZChar.comap (subgroupIncl U) χ = 0 := Subtype.ext (funext h_kχ)
  -- The symbol is additive in both arguments: `(χ, k • r) = (k • χ, r)` on `U`. The first step
  -- holds by definition: restricting a symbol restricts the character and the invariant.
  calc _ = cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) (k • r') := rfl
    _ = cyclicClass (M.restrictTo U).ρ (k • QZChar.comap (subgroupIncl U) χ) r' := by
      simp only [map_nsmul, nsmul_apply]
    _ = 0 := by rw [hχ, map_zero, AddMonoidHom.zero_apply]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- `resH2_cyclicClass_eq_zero_of_nsmul_eq` with its two conditions on `U` (`U` fixes `r`, and
`k • χ` vanishes on `U`) joined in one hypothesis. -/
lemma resH2_cyclicClass_eq_zero {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V} {U : Subgroup Γ} :
    ∀ {w : M.H0}, (k : ℕ) • r = ↑w →
      (∀ g : U, M.ρ g r = r ∧ k • χ.val g = 0) → M.resH2 U (cyclicClass M.ρ χ w) = 0 :=
  fun h_w h_U ↦
    resH2_cyclicClass_eq_zero_of_nsmul_eq h_w (fun g ↦ (h_U g).left) fun g ↦ (h_U g).right

end New.DiscreteModule

end Corestriction

/-! ## Reduction to steps of prime index and corestriction of cocycles -/

section SylowReduction

open _root_.QuotientGroup _root_.QuotientAddGroup _root_.GRHReadable.Subgroup _root_.Subgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : DiscreteModule R Γ} [CompactSpace Γ]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- If the restriction of `α` to `U ⊓ V`, seen as a subgroup of `V`, vanishes, then so does
its restriction to `U ⊓ V` seen as a subgroup of `U`. -/
lemma resH2_subgroupOf_eq_zero_symm {U V : Subgroup Γ} {α : M.H2} :
    (M.restrictTo V).resH2 (U.subgroupOf V) (M.resH2 V α) = 0 →
    (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 U α) = 0 := by
  -- Pull the vanishing class back along the identification of the two copies of `U ⊓ V`.
  let swap : V.subgroupOf U →ₜ* U.subgroupOf V :=
    .mk (.mk' (fun g ↦ ⟨⟨g, Subgroup.mem_subgroupOf.mp g.prop⟩, g.val.prop⟩) (by tauto))
  intro h_zero
  -- By definition, restricting to `U` and then to `U ⊓ V` is the pull-back along `swap` of
  -- restricting to `V` and then to `U ⊓ V`.
  have h_comp : (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 U α) =
      (pairMapH2 swap LinearMap.id) ((M.restrictTo V).resH2 (U.subgroupOf V) (M.resH2 V α)) := by
    induction α using QuotientAddGroup.induction_on
    rfl
  rw [h_comp, h_zero, map_zero]

/-- Let `S ≤ H²(Γ, M)`, and let `α` vanish on an open normal subgroup `W`. Suppose that for
all open `W ≤ V ≤ U` with `V` normal of prime index in `U`: if `α - s` vanishes on `V` for
some `s ∈ S`, then `α - s'` vanishes on `U` for some `s' ∈ S`. Then `α ∈ S`. -/
lemma mem_of_prime_step (S : AddSubgroup M.H2) {α : M.H2} {W : OpenSubgroup Γ} [W.Normal]
    (hW : M.resH2 W α = 0)
    (h_step : ∀ (U : OpenSubgroup Γ) (V : OpenSubgroup U.toSubgroup) [V.Normal], W ≤ U →
      W.toSubgroup.subgroupOf U ≤ V →
      V.index.Prime →
      ∀ s ∈ S,
        (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 → ∃ s' ∈ S, M.resH2 U (α - s') = 0) :
    α ∈ S := by
  -- Suppose that a prime `l` divides the order of `α` modulo `S`.
  suffices addOrderOf (mk' S α) = 1 by simpa
  refine (addOrderOf (mk' S α)).eq_one_iff_not_exists_prime_dvd.mpr fun l l_prime l_dvd ↦ ?_
  have comap_open {L : Subgroup (Γ ⧸ W.1)} : IsOpen (SetLike.coe (comap (mk' W.1) L)) :=
    isOpen_mono (le_comap_mk' _ L) W.isOpen'
  -- Take a maximal `l`-subgroup `K` of `Γ ⧸ W` on whose preimage some `α - s` dies.
  let Dies (U : Subgroup Γ) : Prop := ∃ s ∈ S, M.resH2 U (α - s) = 0
  let Good : Set (Subgroup (Γ ⧸ W.1)) :=
    {L | ∃ n : ℕ, Dies (comap (mk' W.1) L) ∧ Nat.card L = l ^ n}
  -- The trivial subgroup is good: its preimage is `W`, on which `α - 0` dies.
  have hW_dies : M.resH2 (comap (mk' W.1) ⊥) (α - 0) = 0 := by
    rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk', sub_zero]
  have h_bot : ⊥ ∈ Good := ⟨0, ⟨0, S.zero_mem, hW_dies⟩, by simp⟩
  obtain ⟨K, ⟨n, ⟨s, hs, hK_dies⟩, card_K⟩, K_max⟩ :
      ∃ K : Subgroup (Γ ⧸ W.1), Maximal (· ∈ Good) K :=
    Good.toFinite.exists_maximal ⟨⊥, h_bot⟩
  -- A class that dies on an open subgroup is killed by its index. So the index of `K` kills `α`
  -- modulo `S`, `l` divides it, and `K` lies in a subgroup `L` of order `l ^ (n + 1)`.
  have index_kills : K.index • mk' S α = 0 := by
    let UK : OpenSubgroup Γ := ⟨comap (mk' W.1) K, comap_open⟩

    have h_index : UK.index = K.index := by simp [UK, index_comap]
    have hs_zero : mk' S s = 0 := (eq_zero_iff s).mpr hs
    calc K.index • mk' S α = mk' S (UK.index • (α - s)) := by
          rw [map_nsmul, map_sub, hs_zero, sub_zero, h_index]
      _ = 0 := by rw [index_smul_eq_zero_of_resH2 UK hK_dies, map_zero]
  have pow_dvd : l ^ (n + 1) ∣ Nat.card (Γ ⧸ W.1) :=
    calc l ^ (n + 1) = Nat.card K * l := by rw [pow_succ, card_K]
      _ ∣ Nat.card K * K.index :=
        mul_dvd_mul_left (Nat.card K) (l_dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero index_kills))
      _ = Nat.card (Γ ⧸ W.1) := K.card_mul_index
  obtain ⟨L, card_L, K_le⟩ : ∃ L : Subgroup (Γ ⧸ W.1), Nat.card L = l ^ (n + 1) ∧ K ≤ L :=
    Sylow.exists_subgroup_card_pow_succ (hp := ⟨l_prime⟩) pow_dvd card_K
  have index_eq : K.relIndex L = l := by
    -- Indices multiply along `⊥ ≤ K ≤ L`: `l ^ n * [L : K] = l ^ (n + 1)`.
    have h_mul : Nat.card K * K.relIndex L = Nat.card L := by
      simp only [← relIndex_bot_left, relIndex_mul_relIndex ⊥ K L bot_le K_le]
    rw [card_K, card_L, pow_succ] at h_mul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos l_prime.pos n) h_mul
  -- `K` is normal of index `l` in `L`, so `h_step` lifts the vanishing to `L`, against maximality.
  have h_minFac : l = (Nat.card L).minFac := by simp [card_L, l_prime.pow_minFac]
  have hK_normal : (K.subgroupOf L).Normal :=
    normal_of_index_eq_minFac_card (index_eq.trans h_minFac)
  let U : OpenSubgroup Γ := ⟨comap (mk' W.1) L, comap_open⟩
  let V : OpenSubgroup U.1 :=
    ⟨(comap (mk' W.1) K).subgroupOf U, subgroupOf_isOpen _ _ comap_open⟩
  have hV_normal : V.Normal := hK_normal.comap (MonoidHom.subgroupComap (mk' W.1) L)
  have V_prime : V.index.Prime := by
    simp [U, V, ← relIndex.eq_1, relIndex_comap, map_comap_eq_self, index_eq, l_prime]
  have h_dies_V : (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 :=
    resH2_subgroupOf_eq_zero_symm (by rw [hK_dies, map_zero])
  have hW_le_V : W.toSubgroup.subgroupOf U ≤ V := fun _ hg ↦ le_comap_mk' W.1 K hg
  have dies_L : Dies (comap (mk' W.1) L) :=
    h_step U V (le_comap_mk' W.1 L) hW_le_V V_prime s hs h_dies_V
  have L_le : L ≤ K := K_max ⟨n + 1, dies_L, card_L⟩ K_le
  exact l_prime.ne_one (index_eq.symm.trans (relIndex_eq_one.mpr L_le))

end New.DiscreteModule

end SylowReduction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ProfiniteGalois
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Profinite Galois groups: continuity, restriction maps and the Galois correspondence

Infinite Galois theory for an abstract group. `New.IsProGalois Γ K Ω` says that the profinite group
`Γ` acts on the Galois extension `Ω / K` as its Galois group, with open stabilisers. This covers
`Gal(Ω/K)` and its closed subgroups `H` (acting over the fixed field `New.fixedFieldOf H`) at once.
`Fact (IsOpen U)` and `IsClosed H` are used as instances on subgroups.

* `New.continuous_of_equivariant_emb`: a map between such groups that is compatible with a ring
  homomorphism of the top fields is continuous.
* `New.exists_galois_restrict`, `New.isClosedEmbedding_galois_restrict`,
  `New.isOpenEmbedding_galois_restrict`: restriction maps between Galois groups, along a map of the
  top fields or to a smaller base field. The parts of the second one are
  `New.isClosedEmbedding_of_smul_eq_smul`, `New.range_eq_fixingSubgroup_of_smul_eq_smul` and
  `New.index_range_eq_finrank_of_smul_eq_smul`.
* `New.fixedFieldOf_fixingSubgroup`, `New.fixingSubgroup_fixedFieldOf`, `New.finrank_fixedFieldOf`:
  the Galois correspondence between intermediate fields and closed subgroups, with degree equal to
  index.

Notions from other files:
* `New.DiscreteUnits.ofBase`: the homomorphism from K^× to the Γ-invariants of Ω^× (both written
  additively) induced by K → Ω.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

open _root_.Function _root_.MulSemiringAction _root_.InfiniteGalois _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Units _root_.IntermediateField _root_.IsScalarTower _root_.Module _root_.Fact _root_.Subtype _root_.DFunLike _root_.MulAction _root_.Topology _root_.algebraMap

namespace New

variable {Γ K Ω : Type*}
  [Group Γ]
  [TopologicalSpace Γ]
  [Field K]
  [Field Ω]
  [Algebra K Ω]
  [MulSemiringAction Γ Ω]
  [G : IsProGalois Γ K Ω]
  (H U : Subgroup Γ)
  [h : IsClosed (X := Γ) H]
  [Fact (_root_.IsOpen (X := Γ) U)]
  {Γ' L Ω' : Type*}
  [Group Γ']
  [TopologicalSpace Γ']
  [Field L]
  [Field Ω']
  [Algebra L Ω']
  [MulSemiringAction Γ' Ω']
  (j : Ω →+* Ω')

include G

/-! ### The topology of `Γ` and its action on `Ω` -/

variable (Γ Γ')

/-- The units of `K` are exactly the `Γ`-invariant units of `Ω`. -/
lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K)) := by
  refine ⟨coind_injective _ (map_injective (algebraMap K Ω).injective), fun x ↦ ?_⟩
  -- An invariant unit of `Ω` comes from a nonzero element of `K`.
  have h_fixed (g : Γ) : g • ((x.val.toMul : Ωˣ) : Ω) = (x.val.toMul : Ωˣ) :=
    congrArg (fun v : DiscreteUnits Ω ↦ (v.toMul : Ω)) (x.property g)
  obtain ⟨y, hy⟩ : ∃ y : K, algebraMap K Ω y = (x.val.toMul : Ωˣ) :=
    G.isInvariant.isInvariant _ h_fixed
  exact ⟨mk0 y (by grind [ne_zero]), val_injective (_root_.Units.ext hy)⟩

/-! ### Restriction maps -/

/-! ### The Galois correspondence -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.ValuationSubrings
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuation subrings over primes, primes from p-adic embeddings, and the efg formula

Places of an extension `Ω` of a number field `K` are treated as valuation subrings of `Ω` lying over
primes of `𝓞 K`. An embedding `σ` of a number field `E` into an ultrametric normed field over `ℚ_p`
induces a prime of `E` above `p` and extends to the finite adeles of `E`. The formula
`g * (e * f) = [L : K]` is restated in terms of finite places.

## Main definitions and results

* `New.IsPlaceOver.isEquiv`, `New.IsPlaceOver.unique`: `A` induces the `v`-adic valuation up to
  equivalence, and determines `v`.
* `New.FinPlace.isPlaceOver_placeOver`, `New.exists_isPlaceOver_of_val_ne_one`: every `v` has a
  valuation subring of `New.Ω` over it; for `Ω/K` algebraic, every `A` whose valuation is not `1` at
  some nonzero element lies over some `v`.
* `New.finite_ramified`: almost all inertia groups lie in a given open subgroup of `Γ`.
* `New.IsPlaceOver.exists_smul`: the Galois group `Γ` is transitive on the `A` over `v`.
* `New.placeOfEmb`: the prime induced by `σ`; it consists of the integers with `‖σ x‖ < 1`
  (`New.mem_placeOfEmb`) and contains `p` (`New.natCast_mem_placeOfEmb`).
* `New.exists_placeOfEmb_extension`, `New.placeOfEmbExtension`: `σ` extends continuously to the
  completion of `E` at that prime.
* `New.adeleExtension`: the resulting ring homomorphism on finite adeles; it is continuous, extends
  `σ` and sends integral adeles to elements of norm at most one (`New.norm_adeleExtension_le_one`).

Notions from other files:
* `New.FinPlace K`: a nonzero prime of `𝓞 K`; `v.q` is its absolute norm; a `New.ClosurePlace` is a
  valuation subring of `New.Ω`, the algebraic closure of `ℚ`.
* `A x`, for a valuation subring `A` of `Ω`: the value `A.valuation x`; for `x : K`,
  `valuationVia K A x` is `A.valuation (algebraMap K Ω x)`.
* `New.IsProGalois Γ K Ω`: `Γ` is a profinite Galois group of `Ω / K` with open stabilisers.
* `New.inertiaGroup Γ A`: the `σ` in `Γ` that stabilise `A` and act trivially modulo its maximal
  ideal.
* `New.PadicField`: a normed field that is a normed algebra over `ℚ_p`, not necessarily complete.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Places of extensions of number fields as valuation subrings over primes

Places of an extension `Ω` of a number field `K` are handled as valuation subrings `A` of `Ω`.
`New.IsPlaceOver A v` says that an integer of `K` is in the maximal ideal of `A` exactly when it
lies in the prime `v`. The tool is the centre `New.Cohomology.centrePrime K A`, a prime ideal of
`𝓞 K`.
-/

section Places

open _root_.GRHReadable.New _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Cohomology _root_.WithZero _root_.Valuation _root_.GRHReadable.Nat _root_.Nat _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

 namespace New

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

/-- If `A` lies over `v`, then its centre in `𝓞 Ω` lies over the prime `v` of `𝓞 K`. -/
lemma centrePrime_liesOver (h : IsPlaceOver A v) : (centrePrime Ω A).LiesOver v.asIdeal :=
  ⟨(ext fun x ↦ mem_centrePrime.trans (h x)).symm⟩

end IsPlaceOver

/-- The chosen place `placeOver v` of `New.Ω`, the algebraic closure of `ℚ`, lies over `v`. -/
lemma FinPlace.isPlaceOver_placeOver [NumberField K] [Algebra K New.Ω] (v : FinPlace K) :
    IsPlaceOver (placeOver v) v := by
  -- It is enough to find one valuation subring over `v`; take one dominating the local ring of `v`.
  suffices h_ex : ∃ A : ClosurePlace, IsPlaceOver A v from
    isPlaceOver_placeOver_of_exists v h_ex
  obtain ⟨B, hB, h_loc⟩ :=
    exists_factor_valuationRing (algebraMap (v.valuationSubringAtPrime K) New.Ω)
  refine ⟨B, .of_le_centrePrime fun x hx hx_unit ↦ ?_⟩
  -- `x ∈ v` is a nonunit of the local ring, and a local map keeps it a nonunit in `B`.
  have hx_max : algebraMap (𝓞 K) (v.valuationSubringAtPrime K) x ∈ maximalIdeal _ :=
    (over_def (maximalIdeal _) v.asIdeal).le hx
  exact hx_max (h_loc.map_nonunit _ hx_unit)

/-! ### The action of the Galois group on places -/

end New

end Places

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

section PadicEmbedding

open _root_.NumberField _root_.Valued _root_.NormedField _root_.Valuation _root_.ComplexConjugate _root_.IntermediateField _root_.Module _root_.IsDenseInducing _root_.NNReal

namespace New

/-! ### The prime induced by an embedding -/

/-! ### Extension to the completion and to finite adeles -/

/-! ### Compatibility with complex conjugation -/

end New

end PadicEmbedding

/-!
## The formula efg = n for Galois extensions of number fields

`New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg` restates Mathlib's formula
`g * (e * f) = [L : K]` for a finite place `w` of a Galois extension `L / K` of number fields,
counting places (`New.FinPlace`) over `w.below K` instead of prime ideals.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.LocalFields
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.DiscreteUnits.val_ofBase _root_.GRHReadable.New.DiscreteUnits.val_unitsRep _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters

A local field is a field `k` whose absolute Galois group `Γ` acts on an algebraic closure `Ω` and
stabilises a valuation subring `A` of `Ω` (`New.IsLocalGalois`). The trace `O = A ∩ k`
(`New.valRingBelow k A`) must be a discrete valuation ring whose residue field has finite order `q`
(`New.residueCard k A`); completeness is not assumed. `A.valuation` is multiplicative (at most 1 on
`A`). For a uniformiser `π` of `k`, the additive valuation `New.ordRat k A : Ωˣ → ℚ` is normalised
so that `π` has order `1`; it is defined on `DiscreteUnits Ω`, which is `Ωˣ` written additively
(`x.toMul` is the unit). `valuationVia k A c` is `A.valuation` of the image of `c : k` in `Ω`.

## Main definitions and results

* `New.IsLocalGalois.frobenius_spec`: for a henselian local field `k`, `Γ` contains an arithmetic
  Frobenius `φ`. The products of a power `φ ^ n` (`n ≥ 0`) with an element of inertia are dense in
  `Γ`, and `A` is integral over `A ∩ k`. The three parts are `New.IsLocalGalois.exists_isFrob`,
  `New.IsLocalGalois.denseRange_frob_pow_mul_inertia` and
  `New.IsLocalGalois.isIntegral_valRingBelow`.
* `New.IsLocalGalois.of_finite`: a finite extension `k'` of `k` is local, and its ramification index
  `e` and residue degree `f` satisfy `e * f = [k' : k]`. Moreover `e = 1` if the group of `k'`
  contains inertia.
* `New.existsUnique_unramified_char`: for a local field `k` and `r ∈ ℚ/ℤ` there is exactly one
  continuous character of its absolute Galois group that is trivial on inertia and sends a given
  Frobenius to `r`. It comes from the action on roots of unity of order dividing `q ^ m - 1`, `m`
  the order of `r`.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.residueCard k A`: the order of the residue field of A ∩ k (zero if infinite).
* `New.ordRat k A`: the order on Ωˣ normalised on k, chosen so that `n * ordRat k A x = a` exactly
  when `x ^ n` and `π ^ a` have the same valuation, for uniformisers `π` of `k`.
* `New.QZ`: the group ℚ/ℤ; it is given the discrete topology.

## Relation to the literature

Known result: Hilbert ramification theory for infinite Galois extensions, here for local fields.
Places are valuation rings of an algebraic closure acted on by an abstract profinite group, and
local fields are only henselian with finite residue field. Source: J. Neukirch, Algebraic Number
Theory, 1999, I §9, II §§7–9, VI §1; J.-P. Serre, Local Fields, 1979, I §7, IV §2; Stacks Project,
tag 09EE.
-/

/-! ## Existence of Frobenius; Frobenius and inertia are topological generators -/

section LocalFrobenius

open _root_.IsLocalRing _root_.FiniteField _root_.Polynomial _root_.Ideal.Quotient _root_.MulSemiringAction _root_.GRHReadable.Subgroup _root_.Subgroup

/-- If every element of `Γ` maps the valuation subring `A` of `Ω` to itself, then `A`, as the
subring `New.valRingBelow Ω A` of `Ω`, is stable under `Γ`. -/
lemma New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup {Γ Ω : Type*}
    [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) :
    IsInvariantSubring Γ (valRingBelow Ω A).toSubring := by
  constructor
  intro g x hx
  simpa [mem_decompGroup_iff.mp (h_decomp g) x] using hx

/-- Let every element of `Γ` map the valuation subring `A` of `Ω` to itself, so that `Γ` acts on
`A` (as the subring `New.valRingBelow Ω A`) and on its residue field. Then `g` is a Frobenius
element for `q` at `A` (`New.IsFrob`) exactly when it acts on the residue field as `y ↦ y ^ q`. -/
lemma New.isFrob_iff_forall_smul_residue_eq_pow {Γ Ω : Type*} [Group Γ] [Field Ω]
    [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A)
    (g : Γ) (q : ℕ) :
    letI := (New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup
      h_decomp).toMulSemiringAction
    IsFrob A q g ↔ ∀ y : ResidueField (valRingBelow Ω A), g • y = y ^ q := by
  let action_B : MulSemiringAction Γ (valRingBelow Ω A).toSubring :=
    (New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup h_decomp).toMulSemiringAction
  let B : ValuationSubring Ω := valRingBelow Ω A
  -- `g` acts on the residue of `y` through its action on `B`; two residues are equal when the
  -- difference has valuation below `1`.
  have h_smul_residue (y : B) : g • residue B y = residue B (g • y) := rfl
  have h_residue_eq_iff (y z : B) : residue B y = residue B z ↔ A.valuation ((y : Ω) - z) < 1 :=
    Iff.trans (mk_eq_mk_iff_sub_mem y z)
      (Valuation.mem_maximalIdeal_iff Ω (A.valuation.comap (algebraMap Ω Ω)))
  unfold IsFrob
  rw [and_iff_right (h_decomp g), residue_surjective.forall]
  constructor
  · intro h_close y
    rw [h_smul_residue, ← map_pow, h_residue_eq_iff]
    exact h_close y y.property
  · intro h_res x hx
    have h_y : g • residue B ⟨x, hx⟩ = residue B ⟨x, hx⟩ ^ q := h_res ⟨x, hx⟩
    rw [h_smul_residue, ← map_pow, h_residue_eq_iff] at h_y
    exact h_y

/-- Let `Γ` be the absolute Galois group of a henselian local field `K`, `A` the valuation ring of
the algebraic closure `Ω`, and `q` the order of the residue field of `A ∩ K`.
(a) There is an arithmetic Frobenius: `φ ∈ Γ` with `φ • x ≡ x ^ q` modulo the maximal ideal.
(b) For every such `φ`, the products `φ ^ n * i` (`n ≥ 0`, `i` in inertia) are dense in `Γ`.
(c) Every element of `A` (here `New.valRingBelow Ω A`) is integral over `A ∩ K`
(`New.valRingBelow K A`). -/
lemma New.IsLocalGalois.frobenius_spec {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K]
    [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    [L : IsLocalGalois Γ K A] :
    -- (a) an arithmetic Frobenius exists
    (∃ φ : Γ, IsFrob A (residueCard K A) φ) ∧
    -- (b) the products of a power of a Frobenius and an inertia element are dense
    (∀ {φ : Γ}, IsFrob A (residueCard K A) φ →
      DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ)) ∧
    -- (c) the valuation ring of `Ω` is integral over that of `K`
    ∀ x : valRingBelow Ω A, IsIntegral (valRingBelow K A) (x : Ω) := by
  -- `Γ` acts on `B = A` with invariants `A ∩ K`, so `B` is integral and `Γ` surjects onto the
  -- automorphisms of the residue field `R` over that of `A ∩ K`; a lift of `y ↦ y ^ q` is a
  -- Frobenius. For density apply the same surjectivity to the closed subgroup generated by `φ`.
  have h_proGalois : IsProGalois Γ K Ω := L.toIsProGalois
  have h_algClosed : IsAlgClosed Ω := L.toIsAlgClosed
  let B : ValuationSubring Ω := valRingBelow Ω A
  let R : Type _ := ResidueField B
  -- with the discrete topology on `B` the action is continuous, since stabilisers are open
  let uniformSpace_B : UniformSpace B := ⊥
  let action_B : MulSemiringAction Γ B.toSubring :=
    (New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup
      L.mem_decompGroup).toMulSemiringAction
  have smulCommClass_B : SMulCommClass Γ (valRingBelow K A) B :=
    ⟨fun g x y ↦ Subtype.ext (smul_comm g x (y : Ω))⟩
  have continuousSMul_B : ContinuousSMul Γ B := continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    Subgroup.isOpen_mono (fun g hg ↦ Subtype.ext hg) (L.isOpen_stabilizer (x : Ω))
  have h_inv : Algebra.IsInvariant (valRingBelow K A) B Γ := by
    refine ⟨fun ⟨x, hx⟩ h_fix ↦ ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y : K, algebraMap K Ω y = x :=
      L.isInvariant.isInvariant x fun g ↦ congrArg Subtype.val (h_fix g)
    exact ⟨⟨y, hx⟩, rfl⟩
  have h_int : Algebra.IsIntegral (valRingBelow K A) B := h_inv.isIntegral_of_profinite
  -- Every `g` stabilises `A`, so `IsFrob` is a condition on the action on the residue field.
  have isFrob_iff {g : Γ} {q : ℕ} : IsFrob A q g ↔ ∀ y : R, g • y = y ^ q :=
    New.isFrob_iff_forall_smul_residue_eq_pow L.mem_decompGroup g q
  let k : Type _ := ResidueField (valRingBelow K A)
  have finite_k : Finite k := L.finite_residue
  refine ⟨?_, fun {φ} hφ g ↦ ?_, fun x ↦ (h_int.isIntegral x).algebraMap⟩
  · let fintype_k : Fintype k := .ofFinite k
    have isAlgebraic_R : Algebra.IsAlgebraic k R := (algebra_isIntegral_of_liesOver _ _).isAlgebraic
    -- lift the Frobenius automorphism of `R` over `k` to `Γ`
    -- `φ` is untyped: it lies in the stabiliser of the maximal ideal, whose action instance is
    -- found only through `stabilizerHom`
    obtain ⟨φ, hφ⟩ : ∃ φ,
        stabilizerHom (maximalIdeal B) (maximalIdeal (valRingBelow K A)) Γ φ =
          frobeniusAlgEquivOfAlgebraic k R :=
      stabilizerHom_surjective_of_profinite (maximalIdeal (valRingBelow K A)) _ _
    have hq : residueCard K A = Fintype.card k := Fintype.card_eq_nat_card.symm
    refine ⟨φ, isFrob_iff.mpr fun y ↦ ?_⟩
    rw [hq]
    exact AlgEquiv.congr_fun hφ y
  · -- `G` is the closed subgroup generated by `φ`, with invariants `B₀` in `B`.
    let G : Subgroup Γ := (Subgroup.zpowers φ).topologicalClosure
    let B₀ : Subring B := FixedPoints.subring B G
    let P : Ideal B₀ := (maximalIdeal B).under B₀
    have compactSpace_G : CompactSpace G :=
      isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    -- the elements of `B` fixed by `G` are those of `B₀`
    have isInvariant_B₀ : Algebra.IsInvariant B₀ B G := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
    -- The residue `y` of an element fixed by `φ` has `y ^ q = y`, so it lies in the residue field
    -- of `A ∩ K`, which `g` fixes.
    have h_fix (a : B₀) : g • residue B a = residue B a := by
      have h_pow : residue B a ^ residueCard K A = residue B a := by
        have hφ_mem : φ ∈ G := subset_closure ⟨1, zpow_one φ⟩
        have h_fixed : (⟨φ, hφ_mem⟩ : G) • (a : B) = (a : B) := a.property ⟨φ, hφ_mem⟩
        simpa [Subgroup.smul_def, isFrob_iff.mp hφ] using congrArg (residue B) h_fixed
      -- `residue B a` is a root of `X ^ q - X`, which splits over the residue field `k`
      obtain ⟨⟨b⟩, hb⟩ : residue B a ∈ (algebraMap k R).range :=
        splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
          (X_pow_card_sub_X_ne_zero _ Finite.one_lt_card) (by simpa [sub_eq_zero] using h_pow)
      rw [← hb]
      exact congrArg (residue B) (smul_algebraMap g b)
    -- Hence some `s ∈ G` acts on `R` as `g` does, and `s⁻¹ * g` is in the inertia group.
    obtain ⟨s, hs⟩ : ∃ s, -- untyped for the same reason as `φ` above
        stabilizerHom (maximalIdeal B) P G s =
          { toRingAut Γ R g with commutes' := Quot.ind h_fix } :=
      stabilizerHom_surjective_of_profinite (G := G) P (maximalIdeal B) _
    -- the action of `s` on `R` is the map in `hs`
    have h_act (y : R) : (s : Γ) • y = g • y := DFunLike.congr_fun hs y
    have h_ine : (s : Γ)⁻¹ * g ∈ inertiaGroup Γ A := by
      refine New.mem_inertiaGroup_iff.mpr (isFrob_iff.mpr fun y ↦ ?_)
      rw [pow_one, mul_smul, inv_smul_eq_iff, h_act]
    -- In a compact group `s` is a limit of nonnegative powers of `φ`; multiply by `s⁻¹ * g`.
    have hs_mem : (s : Γ) ∈ _root_.closure (Set.range fun n : ℕ ↦ φ ^ n) :=
      (closure_range_zpow_eq_pow φ).le (s : G).property
    let i : inertiaGroup Γ A := ⟨(s : Γ)⁻¹ * g, h_ine⟩
    simpa using map_mem_closure (continuous_mul_const ((s : Γ)⁻¹ * g)) hs_mem
      (Set.forall_mem_range.mpr fun n ↦ Set.mem_range_self (n, i))

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

lemma New.IsLocalGalois.exists_isFrob [L : IsLocalGalois Γ K A] :
    ∃ φ : Γ, IsFrob A (residueCard K A) φ :=
  L.frobenius_spec.left

/-- For an arithmetic Frobenius `φ`, the products `φ ^ n * i` (`n : ℕ`, `i` in the inertia group
of `A`) are dense in `Γ`. -/
lemma New.IsLocalGalois.denseRange_frob_pow_mul_inertia [L : IsLocalGalois Γ K A] {φ : Γ}
    (hφ : IsFrob A (residueCard K A) φ) :
    DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) := by
  obtain ⟨-, h_dense, -⟩ := L.frobenius_spec
  exact h_dense hφ

/-- Every element of `A` (as `New.valRingBelow Ω A`) is integral over `New.valRingBelow K A`. -/
lemma New.IsLocalGalois.isIntegral_valRingBelow [L : IsLocalGalois Γ K A] (x : valRingBelow Ω A) :
    IsIntegral (valRingBelow K A) (x : Ω) := by
  obtain ⟨-, -, h_int⟩ := L.frobenius_spec
  exact h_int x

end LocalFrobenius

namespace New

/-!
## Uniformisers and the normalised additive valuation

The idea: the product of the conjugates of x ∈ Ω lies in k and has the valuation of a power of x
(`New.Cohomology.exists_val_eq_pow_index`), so the order of x is a rational number.
-/

section LocalValuation

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Finset _root_.Finset _root_.Valuation

variable {Γ k Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- A uniformiser `π` of `k` lies in the maximal ideal of `A`: its valuation is below `1`. -/
lemma IsUniformiser.valuationVia_lt_one {π : k} (h : IsUniformiser A π) : valuationVia k A π < 1 :=
  (h π).mpr le_rfl

lemma dvd_iff_valuationVia_le {x y : valRingBelow k A} :
    x ∣ y ↔ valuationVia k A y ≤ valuationVia k A x :=
  (integer.integers _).dvd_iff_le

/-- If A ∩ k is a discrete valuation ring, then π ∈ k is a uniformiser for A if and only if π
lies in A ∩ k and is irreducible there. -/
lemma isUniformiser_iff_irreducible [IsDiscreteValuationRing (valRingBelow k A)] {π : k} :
    IsUniformiser A π ↔ ∃ h : π ∈ valRingBelow k A, Irreducible (⟨π, h⟩ : valRingBelow k A) := by
  -- Unfold both sides to inequalities of the valuation `v` of `A` read on `k`: the maximal ideal of
  -- `A ∩ k` is `(π)` when `v a < 1 ↔ v a ≤ v π` for all `a` with `v a ≤ 1`.
  -- `↓`: the plain `mem_maximalIdeal_iff` is too late, simp first turns membership into `¬IsUnit`
  simp [irreducible_iff_uniformizer, Ideal.ext_iff, ↓mem_maximalIdeal_iff, mem_span_singleton,
    dvd_iff_valuationVia_le, ← comap_apply, IsUniformiser]
  set v : Valuation k A.ValueGroup := A.valuation.comap (algebraMap k Ω)
  show (∀ x : k, v x < 1 ↔ v x ≤ v π) ↔ v π ≤ 1 ∧ ∀ a : k, v a ≤ 1 → (v a < 1 ↔ v a ≤ v π)
  refine ⟨fun h_unif ↦ ⟨((h_unif π).mpr le_rfl).le, fun a _ ↦ h_unif a⟩,
    fun ⟨hπ_le, h_unif⟩ x ↦ ?_⟩
  -- for `v x > 1 ≥ v π` both sides are false
  exact if hx : v x ≤ 1 then h_unif x hx
    else iff_of_false (fun h_lt ↦ hx h_lt.le) (fun h_le ↦ hx (h_le.trans hπ_le))

/-- If all of Γ = Gal(Ω / k) maps the valuation subring A to itself, then for x ∈ Ω the power
x ^ m, with m the number of conjugates of x (the index of its stabiliser), has the valuation of an
element of k. -/
lemma Cohomology.exists_val_eq_pow_index [h_galois : IsProGalois Γ k Ω]
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) (x : Ω) :
    ∃ c : k, valuationVia k A c = A.valuation x ^ (stabilizer Γ x).index := by
  -- The product of the finitely many conjugates of `x` is fixed by `Γ`, so it comes from `k`.
  have fintype_orbit : Fintype (orbit Γ x) := (isLocallyConstant_smul x).range_finite.fintype
  have h_fixed (g : Γ) : g • ∏ y : orbit Γ x, (y : Ω) = ∏ y : orbit Γ x, (y : Ω) :=
    smul_prod'.trans (Equiv.prod_comp (toPerm g) fun y : orbit Γ x ↦ (y : Ω))
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k Ω c = ∏ y : orbit Γ x, (y : Ω) :=
    h_galois.isInvariant.isInvariant _ h_fixed
  -- All of `Γ` is the decomposition group, so every conjugate has the valuation of `x`.
  have h_val : ∀ y : orbit Γ x, A y = A x := by
    rintro ⟨_, g, rfl⟩
    exact decompGroup.val_smul (h_decomp g) x
  refine ⟨c, ?_⟩
  calc valuationVia k A c = ∏ y : orbit Γ x, A y := by simp [valuationVia, hc]
    _ = A x ^ (stabilizer Γ x).index := by simp [h_val, index_stabilizer]

/-- If π is a uniformiser of k for A and x in the valuation ring 𝒪 of k has the valuation of
π^a, then #(𝒪/x) = q^a, with q the order of the residue field. -/
lemma IsUniformiser.card_quotient_span_eq_pow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : valRingBelow k A} (a : ℕ)
    (hx : valuationVia k A x = valuationVia k A π ^ a) :
    Nat.card (valRingBelow k A ⧸ span {x}) = residueCard k A ^ a := by
  -- `x` generates the `a`-th power of the maximal ideal, which `π` generates.
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨hπ_mem, hπ_irr⟩ := isUniformiser_iff_irreducible.mp h
  have h_span : span {x} = IsLocalRing.maximalIdeal (valRingBelow k A) ^ a := by
    rw [hπ_irr.maximalIdeal_eq, span_singleton_pow]
    -- `x` and `π ^ a` have the same valuation, so each divides the other
    refine le_antisymm ?_ ?_
    · rw [span_singleton_le_span_singleton, dvd_iff_valuationVia_le]
      simp [hx, valuationVia]
    · rw [span_singleton_le_span_singleton, dvd_iff_valuationVia_le]
      simp [hx, valuationVia]
  have h_card : Submodule.cardQuot (IsLocalRing.maximalIdeal (valRingBelow k A) ^ a) =
      Submodule.cardQuot (IsLocalRing.maximalIdeal (valRingBelow k A)) ^ a :=
    cardQuot_pow_of_prime h_dvr.not_a_field'
  -- the residue field is the quotient by the maximal ideal
  change Nat.card (valRingBelow k A ⧸ span {x}) =
    Nat.card (valRingBelow k A ⧸ IsLocalRing.maximalIdeal (valRingBelow k A)) ^ a
  rw [h_span, ← Submodule.cardQuot_apply, h_card, Submodule.cardQuot_apply]

/-- A non-zero element of the local field k has the valuation of an integral power of the
uniformiser π. -/
lemma IsUniformiser.exists_valuationVia_eq_zpow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) (x : k) (hx : x ≠ 0) :
    ∃ a : ℤ, valuationVia k A x = valuationVia k A π ^ a := by
  -- In the discrete valuation ring, `x = u • π ^ a` with a unit `u`, of valuation `1`.
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨hπ_mem, hπ_irr⟩ := isUniformiser_iff_irreducible.mp h
  obtain ⟨a, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ_irr hx
  have hu : valuationVia k A (u : valRingBelow k A) = 1 :=
    (valuationSubring.integers _).valuation_unit u
  exact ⟨a, by simp [Units.smul_def, Algebra.smul_def, valuationVia, hu]⟩

/-- Let `Γ` be the Galois group of `Ω / k`, where `Ω` is algebraically closed of characteristic 0,
`Γ` stabilises the valuation subring `A`, and `A ∩ k` is a discrete valuation ring with finite
residue field (`IsLocalGalois`). If `k` has a uniformiser `π`, then there is an additive map `f`
from `Ωˣ` (written additively as `DiscreteUnits Ω`) to `ℚ` with the following property, which
defines `New.ordRat`: for every uniformiser `p` of `k`, every `x`, every `n : ℕ` and every `a : ℤ`,
the `A`-valuation of `x` raised to the power `n` equals `valuationVia k A p ^ a` exactly when
`n * f x = a`. -/
lemma IsUniformiser.exists_addMonoidHom_valuation_pow_eq_iff (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) :
    ∃ f : DiscreteUnits Ω →+ ℚ, ∀ p : kˣ, IsUniformiser A p.val →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia k A p ^ a ↔ n * f x = a := by
  -- The product of the `m x` conjugates of `x` has the valuation of `x ^ m x`, and that of some
  -- `π ^ b x`; put `f x = b x / m x`.
  let m (x : DiscreteUnits Ω) : ℕ := (stabilizer Γ (x.toMul : Ω)).index
  have hm (x : DiscreteUnits Ω) : m x ≠ 0 :=
    index_ne_zero_iff_finite.mpr (quotient_finite_of_isOpen _ (L.isOpen_stabilizer _))
  have hm_ne (x : DiscreteUnits Ω) : (m x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm x)
  have h_norm (x : DiscreteUnits Ω) :
      ∃ b : ℤ, A.valuation x.toMul ^ m x = valuationVia k A π ^ b := by
    obtain ⟨c, hc⟩ := exists_val_eq_pow_index L.mem_decompGroup (x.toMul : Ω)
    have hc_ne : c ≠ 0 := by
      rintro rfl
      simpa [valuationVia] using hc.ge
    rw [← hc]
    exact h.exists_valuationVia_eq_zpow L c hc_ne
  choose b hb using h_norm
  -- In both steps clear denominators and use that `a ↦ v(π) ^ a` is injective, as `0 < v(π) < 1`.
  have hπ_pos : 0 < valuationVia k A π := by simp [pos_iff]
  have h_inj : Function.Injective fun a : ℤ ↦ valuationVia k A π ^ a :=
    zpow_right_injective₀ hπ_pos h.valuationVia_lt_one.ne
  have h_add (x y : DiscreteUnits Ω) : (b (x + y) / m (x + y) : ℚ) = b x / m x + b y / m y := by
    suffices h_int : b (x + y) * m x * m y = m (x + y) * (m y * b x + m x * b y) by
      have h_int_ℚ : (b (x + y) : ℚ) * m x * m y = m (x + y) * (m y * b x + m x * b y) := by
        exact_mod_cast h_int
      field_simp [hm_ne]
      linear_combination h_int_ℚ
    -- both sides give the valuation of `(x y) ^ (m (x + y) * m x * m y)`
    apply h_inj
    show valuationVia k A π ^ (b (x + y) * m x * m y) =
      valuationVia k A π ^ (m (x + y) * (m y * b x + m x * b y) : ℤ)
    simp [zpow_add₀ hπ_pos.ne', zpow_mul, ← hb, mul_comm, pow_right_comm, ← mul_pow]
  let f : DiscreteUnits Ω →+ ℚ := .mk' (fun x ↦ b x / m x) h_add
  have hf (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ) :
      A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * f x = a := by
    have h_iff_ℚ : (n : ℚ) * f x = a ↔ n * b x = m x * a := by
      rw [show f x = b x / m x from rfl, ← mul_div_assoc, div_eq_iff (hm_ne x), mul_comm (a : ℚ)]
      exact_mod_cast Iff.rfl
    rw [h_iff_ℚ, ← h_inj.eq_iff, ← pow_left_inj₀ zero_le zero_le (hm x), pow_right_comm, hb x]
    -- both sides now compare powers of `v(π)`
    simp [zpow_mul, mul_comm]
  -- Any two uniformisers have the same valuation, so `f` has the property for every uniformiser.
  have h_unif (p : kˣ) (hp : IsUniformiser A p.val) : valuationVia k A π = valuationVia k A p :=
    ((hp π).mp h.valuationVia_lt_one).antisymm ((h p).mp hp.valuationVia_lt_one)
  exact ⟨f, fun p hp ↦ by simpa only [← h_unif p hp] using hf⟩

/-- Let k be a henselian local field with uniformiser π. For x ∈ Ω^×, n ∈ ℕ and a ∈ ℤ, x^n and π^a
have equal A-valuation if and only if n·ord(x) = a, where ord is the order normalised on k. -/
lemma IsUniformiser.valuation_pow_eq_zpow_iff_mul_ordRat_eq (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : DiscreteUnits Ω} (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * ordRat k A x = a :=
  valuation_pow_eq_iff_mul_ordRat_eq_of_exists k A (h.exists_addMonoidHom_valuation_pow_eq_iff L) π
    h x n a

lemma IsLocalGalois.exists_isUniformiser (L : IsLocalGalois Γ k A) :
    ∃ π : kˣ, IsUniformiser A π.val := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := h_dvr.exists_irreducible
  exact ⟨.mk0 (π : k) (by simpa using hπ.ne_zero),
    isUniformiser_iff_irreducible.mpr ⟨π.property, hπ⟩⟩

end LocalValuation

/-! ## Finite extensions, ramification index and residue degree -/

section LocalExtension

open _root_.GRHReadable.Nat _root_.Nat _root_.IsLocalRing _root_.Module _root_.Algebra.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Subtype _root_.Nat.Subtype _root_.Rat _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure _root_.Rat.IsIntegralClosure _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField

universe w

variable {Γ k : Type*} {Ω : Type w} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [G : IsLocalGalois Γ k A]

variable (k A) in
/-- For fields `k` and `k'` inside `Ω`, at the valuation subring `A`: the number `e` is the
ramification index and `f` the residue degree of `k'` over `k`, and their product is `n`. -/
structure IsRamificationData (k' : Type*) [Field k'] [Algebra k' Ω] (n e f : ℕ) : Prop where
  /-- The product of `e` and `f` is `n`. -/
  mul_eq : e * f = n
  /-- The orders of the residue fields satisfy `q' = q ^ f`. -/
  residueCard_eq : residueCard k' A = residueCard k A ^ f
  /-- The normalised additive valuations satisfy `ord' = e • ord`. -/
  ordRat_eq : ordRat k' A = e • ordRat k A

variable (k A) in
/-- The field `k'` inside `Ω` is local with group `V ≤ Γ`, and its ramification index, residue
degree and valuation ring are those of an extension of `k` of degree `V.index`. -/
structure IsLocalExtension (V : Subgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω] : Prop where
  /-- The field `k'` is local with group `V`. -/
  isLocalGalois : IsLocalGalois V k' A
  /-- There are `e` and `f` with `e * f = V.index`, and `e = 1` if `V` contains inertia. -/
  exists_isRamificationData :
    ∃ e f : ℕ, IsRamificationData k A k' V.index e f ∧ (inertiaGroup Γ A ≤ V → e = 1)
  /-- For the valuation rings, `#(O' / n) = #(O / n) ^ V.index`; an infinite order is `0`. -/
  card_quotient (n : ℕ) :
    Nat.card (valRingBelow k' A ⧸ span {(n : valRingBelow k' A)}) =
      Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) ^ V.index

/-- Let `k` be local (the instance `G`) and `k'` local with group `V`, over `k` inside `Ω`, with
uniformisers `π` of `k` and `π'` of `k'`. If `π` has the valuation of `π' ^ e`, then the orders
normalised on `k'` and on `k` satisfy `ordRat k' A = e • ordRat k A`. -/
lemma ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow {V : Subgroup Γ} {k' : Type*}
    [Field k'] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] (L : IsLocalGalois V k' A)
    {π : kˣ} (hπ : IsUniformiser A π.val) {π' : k'ˣ} (hπ' : IsUniformiser A π'.val) {e : ℕ}
    (hπ_val : valuationVia k' A (algebraMap k k' π) = valuationVia k' A π'.val ^ (e : ℤ)) :
    ordRat k' A = e • ordRat k A := by
  refine AddMonoidHom.ext fun x ↦ ?_
  -- `n * ord x = a` means that `x ^ n` has the valuation of the `a`-th power of a uniformiser.
  -- With `ordRat k A x = a / d`, `x ^ d` has the valuation of `π ^ a`, that is of `π' ^ (e * a)`,
  -- so `d * ordRat k' A x = e * a`.
  set r : ℚ := ordRat k A x
  have h_π : valuationVia k A π.val = valuationVia k' A π'.val ^ (e : ℤ) := by
    simpa [valuationVia, IsScalarTower.algebraMap_apply k k' Ω] using hπ_val
  have h_k' : A.valuation x.toMul ^ r.den = valuationVia k' A π'.val ^ ((e : ℤ) * r.num) := by
    rw [zpow_mul, ← h_π]
    exact (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq G r.den r.num).mpr (den_mul_eq_num r)
  have h_mul : (r.den : ℚ) * ordRat k' A x = ((e : ℤ) * r.num : ℤ) :=
    (hπ'.valuation_pow_eq_zpow_iff_mul_ordRat_eq L r.den _).mp h_k'
  show ordRat k' A x = e • r
  refine mul_left_cancel₀ (a := (r.den : ℚ)) (by positivity) ?_
  rw [h_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← den_mul_eq_num r]
  ring

/-- If an open subgroup `V` of `Γ` contains inertia and the power `σ ^ f` (`f ≠ 0`) of an
arithmetic Frobenius `σ`, then `V` has index at most `f`. -/
lemma index_le_of_isFrob_pow_mem {V : OpenSubgroup Γ} {σ : Γ}
    (hσ : IsFrob A (residueCard k A) σ) {f : ℕ} [NeZero f]
    (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) (h_pow : σ ^ f ∈ (V : Subgroup Γ)) :
    V.index ≤ f := by
  -- The elements `σ ^ m * g` with `g` in inertia are dense, and lie in the coset of `σ ^ (m % f)`.
  have h_cover (γ : Γ) :
      (γ : Γ ⧸ (V : Subgroup Γ)) ∈
        Set.range fun i : Fin f ↦ ((σ ^ i.val : Γ) : Γ ⧸ (V : Subgroup Γ)) := by
    refine isClosed_property (G.denseRange_frob_pow_mul_inertia hσ)
      ((Set.finite_range _).isClosed.preimage (by fun_prop))
      (fun ⟨m, g⟩ ↦ ⟨.ofNat f m, ?_⟩) γ
    -- `σ ^ (m % f)` and `σ ^ m * g` lie in the same coset, as `σ ^ f ∈ V` and `g ∈ V`.
    have h_coset : ((σ ^ (m % f) : Γ) : Γ ⧸ (V : Subgroup Γ)) =
        ((σ ^ m * (g : Γ) : Γ) : Γ ⧸ (V : Subgroup Γ)) := by
      simp [mod_def, h_ine g.property, h_pow, pow_sub, mul_div_le, pow_mul, pow_mem]
    simpa using h_coset
  simpa [Subgroup.index] using card_le_card_of_surjective
    (fun i : Fin f ↦ ((σ ^ i.val : Γ) : Γ ⧸ (V : Subgroup Γ))) (Quotient.ind h_cover)

/-- A finite extension of a local field is local. Here `Γ` is the Galois group of an algebraically
closed field `Ω` of characteristic 0 over `k`, stabilising the valuation subring `A`, with `A ∩ k` a
discrete valuation ring with finite residue field. Given an open subgroup `V` of `Γ` and a finite
extension `k'` of `k` inside `Ω` with Galois group `V`, the claim is that `k'` is local in the same
sense with group `V` and ring `A`, and that its ramification index, residue degree and valuation
ring are those of an extension of `k` of degree `V.index`. -/
lemma IsLocalGalois.isLocalExtension (V : OpenSubgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' := by
  -- The valuation ring `P` of `k'` is the integral closure of the ring `O` of `k`, hence free of
  -- rank `[k' : k]` over `O`. Counting `O / π` and `P / π` gives `e * f = [k' : k]`; if `V`
  -- contains inertia, then `Γ / V` has at most `f` elements, since the powers of a Frobenius `σ`
  -- meet every coset and `σ ^ f ∈ V`.
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := G.isDiscreteValuationRing
  have h_fin : Finite (ResidueField (valRingBelow k A)) := G.finite_residue
  obtain ⟨π, hπ⟩ : ∃ π : kˣ, IsUniformiser A π.val := G.exists_isUniformiser
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ, IsFrob A (residueCard k A) σ := G.exists_isFrob
  have h_index : V.index = finrank k k' :=
    (eq_fixingSubgroup_of_isProGalois (V := (V : Subgroup Γ))).right
  let O : ValuationSubring k := valRingBelow k A
  let P : ValuationSubring k' := valRingBelow k' A
  have charZero_k : CharZero k := (algebraMap k Ω).charZero
  -- each `x : P` is integral over `O` in `Ω`, hence in `k'`, hence in `P`
  have isIntegral_OP : Algebra.IsIntegral O P :=
    ⟨fun x ↦ (G.isIntegral_valRingBelow ⟨algebraMap k' Ω x, x.property⟩).tower_bot_of_field
      |>.tower_bot val_injective⟩
  have isNoetherian_OP : IsNoetherian O P := isNoetherian O k k' P
  have isNoetherianRing_P : IsNoetherianRing P := isNoetherianRing O k k' P
  have faithfulSMul_OP : FaithfulSMul O P := .tower_bot O P k'
  -- `P` is a noetherian valuation ring, not a field, with residue field finite over that of `O`.
  have L : IsLocalGalois (V : Subgroup Γ) k' A :=
    { mem_decompGroup := fun g ↦ G.mem_decompGroup g
      isDiscreteValuationRing :=
        { not_a_field' := ne_bot_of_liesOver_of_ne_bot h_dvr.not_a_field' _ }
      finite_residue := finite_of_finite h_fin }
  obtain ⟨π', hπ'⟩ := L.exists_isUniformiser
  -- `P / x = (O / x) ⊗ P` is free of rank `[k' : k]` over `O / x`.
  have h_card (x : O) :
      Nat.card (P ⧸ span {algebraMap O P x}) = Nat.card (O ⧸ span {x}) ^ V.index := by
    have h_equiv : Nat.card (P ⧸ (span {x}).map (algebraMap O P)) =
        Nat.card (Fin (finrank O P) → O ⧸ span {x}) :=
      card_congr ((quotIdealMapEquivQuotTensor P (span {x})).toEquiv.trans
        (basis (O ⧸ span {x}) (finBasis O P)).equivFun.toEquiv)
    simpa [map_span, card_fun, h_index, IsFractionRing.finrank_eq O k P k'] using h_equiv
  -- The ramification index `e`: `π` has the valuation of `π' ^ e`, and `e ≥ 0` as `π` is integral.
  obtain ⟨e, he⟩ : ∃ e : ℤ, valuationVia k' A (algebraMap k k' π) = valuationVia k' A π' ^ e :=
    hπ'.exists_valuationVia_eq_zpow L _ (by simp)
  -- `v(π') ^ e = v(π) ≤ 1` and `v(π') < 1`.
  have he_nonneg : 0 ≤ e := by
    simpa [zero_lt_iff, hπ'.valuationVia_lt_one, valuationVia, he,
      IsScalarTower.algebraMap_apply k k' Ω]
      using hπ.valuationVia_lt_one.le
  lift e to ℕ using he_nonneg
  let f : ℕ := finrank (ResidueField O) (ResidueField P)
  have hq : residueCard k' A = residueCard k A ^ f := natCard_eq_pow_finrank
  -- Put `q = residueCard k A`. By `IsUniformiser.card_quotient_span_eq_pow`, `O / π` has `q`
  -- elements and `P / π` has `(q ^ f) ^ e`; by `h_card` the latter has `q ^ V.index`.
  have h_ef : e * f = V.index := by
    let π₀ : O := ⟨π, hπ.valuationVia_lt_one.le⟩
    have h_count : residueCard k' A ^ e = Nat.card (O ⧸ span {π₀}) ^ V.index := by
      rw [← h_card π₀, hπ'.card_quotient_span_eq_pow L e he]
    refine Nat.pow_right_injective h_fin.one_lt_card ?_
    simpa [O, π₀, pow_mul', hq, hπ.card_quotient_span_eq_pow G 1] using h_count
  refine ⟨L, ⟨e, f, ⟨h_ef, hq, ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow L hπ hπ' he⟩,
    fun (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) ↦ ?_⟩, fun n ↦ mod_cast h_card n⟩
  -- `σ ^ f` and a Frobenius `τ ∈ V` of `k'` differ by an element of inertia.
  obtain ⟨τ, hτ⟩ : ∃ τ : (V : Subgroup Γ), IsFrob A (residueCard k' A) τ := L.exists_isFrob
  have h_pow : σ ^ f ∈ (V : Subgroup Γ) := by
    have h_frob : IsFrob A (residueCard k' A) (σ ^ f) := by simpa only [hq] using hσ.pow f
    simpa [mul_mem_cancel_right τ.property] using h_ine (h_frob.inv_mul_mem_inertiaGroup hτ)
  have h_pos : 0 < V.index := h_index.trans_gt finrank_pos
  have neZero_f : NeZero f := ⟨by lia⟩
  have h_le : V.index ≤ f := index_le_of_isFrob_pow_mem hσ h_ine h_pow
  -- `0 < e * f = V.index ≤ f` forces `e = 1`.
  nlinarith

/-- A finite extension of a local field is local: `New.IsLocalGalois.isLocalExtension`, with `k'` by
default the fixed field in `Ω` of the open subgroup `V` of `Γ`. -/
lemma IsLocalGalois.of_finite (V : OpenSubgroup Γ)
    (k' : Type w := fixedFieldOf (V : Subgroup Γ)) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' :=
  G.isLocalExtension V k'

/-- The fixed field of an open subgroup `V` of `Γ` is local, a finite extension of `k`
(`New.IsLocalExtension`). -/
lemma IsLocalGalois.isLocalExtension_fixedFieldOf (V : OpenSubgroup Γ) :
    IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) :=
  G.isLocalExtension V (fixedFieldOf (V : Subgroup Γ))

/-- Over a local field `k`, an element of `Ωˣ` fixed by the inertia group has integral order,
for the order normalised on `k`. -/
lemma IsLocalGalois.exists_ordRat_eq_intCast {x : DiscreteUnits Ω}
    (h_fixed : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) :
    ∃ n : ℤ, ordRat k A x = n := by
  -- The field fixed by the stabiliser `V` of `x` contains `x` and is unramified over `k`, so its
  -- normalised order agrees with that of `k`.
  obtain ⟨V, hV⟩ :
      ∃ V : OpenSubgroup Γ, ∀ g : Γ, g ∈ (V : Subgroup Γ) ↔ g • (x.toMul : Ω) = x.toMul :=
    ⟨⟨MulAction.stabilizer Γ _, G.isOpen_stabilizer _⟩, fun _ ↦ .rfl⟩
  have h_ext : IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) :=
    G.isLocalExtension_fixedFieldOf V
  have h_local : IsLocalGalois (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) A :=
    h_ext.isLocalGalois
  obtain ⟨e, f, h_data, h_unram⟩ : ∃ e f : ℕ,
      IsRamificationData k A (fixedFieldOf (V : Subgroup Γ)) (V : Subgroup Γ).index e f ∧
        (inertiaGroup Γ A ≤ (V : Subgroup Γ) → e = 1) :=
    h_ext.exists_isRamificationData
  -- The inertia group fixes `x`, so it lies in `V`, and the extension is unramified.
  have h_inertia_le : inertiaGroup Γ A ≤ (V : Subgroup Γ) := fun g hg ↦
    (hV g).mpr (congrArg (fun y : DiscreteUnits Ω ↦ y.toMul.val) (h_fixed g hg))
  obtain rfl : e = 1 := h_unram h_inertia_le
  have h_ord : ordRat (fixedFieldOf (V : Subgroup Γ)) A = ordRat k A :=
    h_data.ordRat_eq.trans (one_smul _ _)
  obtain ⟨π, hπ⟩ : ∃ π : (fixedFieldOf (V : Subgroup Γ))ˣ, IsUniformiser A π.val :=
    h_local.exists_isUniformiser
  -- In that field `x` has the valuation of an integral power `π ^ n`.
  let y : fixedFieldOf (V : Subgroup Γ) := ⟨x.toMul, fun g ↦ (hV g).mp g.property⟩
  have hy_ne : y ≠ 0 := fun h_zero ↦ x.toMul.ne_zero (congrArg Subtype.val h_zero)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, A.valuation (x.toMul : Ω) =
      valuationVia (fixedFieldOf (V : Subgroup Γ)) A π.val ^ n :=
    hπ.exists_valuationVia_eq_zpow h_local y hy_ne
  have h_eq : (1 : ℕ) * ordRat (fixedFieldOf (V : Subgroup Γ)) A x = n :=
    (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq h_local 1 n).mp ((pow_one _).trans hn)
  exact ⟨n, by simpa [h_ord] using h_eq⟩

end LocalExtension

/-!
## Unramified characters with a given value at Frobenius

* `New.exists_openNormalSubgroup_apply_eq`: a continuous map from `Γ × Y` (`Γ` a Galois group as in
  `New.IsProGalois`, `Y` compact) to a discrete space satisfies `f (u, y) = f (1, y)` on an open
  normal subgroup.
-/

section UnramifiedCharacters

variable {Γ Ω k : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

/-- For the Galois group `Γ` of `Ω` over `k` (`New.IsProGalois`), a compact space `Y`, a discrete
space `X` and a continuous `f : Γ × Y → X`, there is an open normal subgroup `U` of `Γ` with
`f (u, y) = f (1, y)` for all `u ∈ U` and all `y`. -/
lemma exists_openNormalSubgroup_apply_eq {Y X : Type*} [IsProGalois Γ k Ω] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y : Y, f (u, y) = f (1, y) := by
  -- The set of `(u, y)` with `f (u, y) ≠ f (1, y)` is closed, and so is its projection to `Γ`, as
  -- `Y` is compact. The complement is an open neighbourhood of `1`.
  have h_closed : IsClosed {p : Γ × Y | f p ≠ f (1, p.snd)} :=
    (isClosed_discrete {x : X × X | x.fst ≠ x.snd}).preimage (hf.prodMk (by fun_prop))
  simpa [Set.subset_def] using ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosedMap_fst_of_compactSpace _ h_closed).isOpen_compl

end UnramifiedCharacters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.completionAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology

This file studies the Galois cohomology of `Ωˣ` for a group Γ acting on a field Ω. The group `Ωˣ` is
written additively (`New.DiscreteUnits`, with action `New.unitsRep`). In the last two sections Γ is
the profinite Galois group of Ω/K (`New.IsProGalois`). Take a continuous character χ : Γ → ℚ/ℤ with
kernel U and a Γ-invariant w in `Ωˣ`. The symbol (χ, w) = `New.cyclicClass ρ χ w` is the class in H²
of (g, h) ↦ carry(χ(g), χ(h))·w. The file first treats cup products of 1-cocycles, annihilators of
pairings, and a descent lemma for semilinear actions. Finally it shows that the classes vanishing on
U are the symbols (χ, w), and that (χ, w) = 0 exactly when w is a norm from U, that is, a field norm
from the field cut out by χ.

## Main definitions and results

* `New.cupProduct`, `New.cupProduct_flip`: the cup product of 1-cocycles, with values in `H²`, and
  its anticommutativity; `New.DiscreteModule.evalCup` is the case of the evaluation pairing.
* `New.Period.mem_span_fixed`: for a semilinear action, a vector fixed by a subgroup U of finite
  index is a linear combination of invariant vectors, provided every element outside U moves some
  U-fixed scalar. The invariant vectors are traces over the finitely many cosets, and Dedekind's
  independence of characters shows that their span contains the vector.
* `New.hilbert90_unitsRep`: Hilbert 90, every continuous 1-cocycle with values in `Ωˣ` is a
  coboundary.
* `New.exists_kummer_cocycle`: if `Γ` fixes the `n`-th roots of unity (`ζ ^ k` is
  `New.rootPowHom Ω n k` for a chosen primitive `n`-th root of unity `ζ`), an invariant `x = a ^ n`
  gives a homomorphism `f : Γ → ℤ/n` with `g a / a = ζ ^ f g`.
* `New.mk_eq_neg_cyclicClass_ofZModCocycle`: the cup product of `g ↦ g a / a` with `ξ : Γ → ℤ/n` is
  minus the cyclic class of `ξ / n` and `a ^ n`.
* `New.QZChar.cyclicClass_spec`: the classes in `H²(Γ, Ωˣ)` that die on `U` are the symbols `(χ, w)`
  of `New.cyclicClass` with `w` in `Kˣ` (embedded in `Ωˣ` by `New.DiscreteUnits.ofBase`), and
  `(χ, w) = 0` exactly when `w` is a norm from `U`. The two hard directions are
  `New.QZChar.exists_eq_cyclicClass_of_resH2_eq_zero` and
  `New.QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero`.

Notions from other files:
* `New.DiscreteModule R Γ`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of Γ; `New.Z1 ρ` and `New.Z2 ρ` are its continuous 1- and 2-cocycles.
* `New.unitsRep`: the ℤ-linear representation of Γ on Ω^× (written additively) coming from the
  action of Γ on the field Ω by ring automorphisms.
* `New.DiscreteModule.H2`: The continuous cohomology H²(Γ,A) of a discrete Γ-module A: 2-cocycles
  modulo the functions (g,h) ↦ g c(h) − c(gh) + c(g) with c continuous.
* `New.QZ` is ℚ/ℤ. `New.QZ.carry`: for a, b in ℚ/ℤ, the integer part (0 or 1) of the sum of their
  representatives in [0,1); `New.cyclicClass ρ χ w` is the class of the cocycle (g,h) ↦ carry(χ(g),
  χ(h))·w.
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known result: the parts of Galois cohomology in degrees ≤ 2 listed above, namely cup products,
Hilbert 90, Kummer cocycles and the symbols of cyclic extensions. Only explicit continuous cocycles
are used. Shapiro's lemma and corestriction (summation of functions on a coset space) come from
`Lib.ClassField.GaloisCohomology.ShapiroCorestriction`. Source: J.-P. Serre, Galois Cohomology
(1997); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI;
Atiyah–Wall in Cassels–Fröhlich (1967), IV §8.
-/

noncomputable section

/-!
## Elementary lemmas on the multiplicative group written additively

`New.DiscreteUnits Ω` is the group `Ωˣ` written additively, and `(x.toMul : Ω)` is the field element
underlying `x`.
-/

/-!
## Cup products, Hom modules and orders of annihilators

Orders are `Nat.card`, which is `0` for infinite groups.

* `New.DiscreteModule.cartierDual`: additive maps `M → Ωˣ` for finite `M`, with
  `g • f = g ∘ f ∘ g⁻¹`.
-/

namespace New

open _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.QuotientAddGroup _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.DFunLike _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The multiplicative group Ω^×, written additively, as a discrete module with its continuous
action of Γ. -/
abbrev unitsModule : DiscreteModule ℤ Γ :=
  of (unitsRep (Γ := Γ) (Ω := Ω)) <|
    -- the orbit map of each unit is locally constant
    continuous_prod_of_discrete_right.2 fun x ↦
      ((isLocallyConstant_smul x.1).desc (fun g ↦ unitsRep g x) Units.val
        Units.val_injective).continuous

/-! ### Annihilators -/

/-! ### Hom modules and cup products -/

end New

/-! ## Galois descent from a subgroup of finite index -/

section GaloisDescentSpan

open _root_.Submodule _root_.GRHReadable.Subgroup _root_.Subgroup _root_.FixedPoints _root_.QuotientGroup _root_.Quotient _root_.Submodule.Quotient _root_.QuotientGroup.Quotient _root_.MulDistribMulAction _root_.MulAction _root_.Pi

/-- Galois descent. Let `G` act on the field `A`, let `τ` be semilinear along `j : Γ →* G`, and let
`U` have finite index in `G` and be the fixer of its own fixed scalars. A vector `y` fixed by every
`g` with `j g ∈ U` lies in the `A`-span of the vectors fixed by all of `Γ`. -/
lemma New.Period.mem_span_fixed {G Γ A V R : Type*} [Group G] [Group Γ] [Field A]
    [AddCommGroup V] [Module A V] [MulSemiringAction G A] [Semiring R] [Module R V] (j : Γ →* G)
    {U : Subgroup G} [Finite (G ⧸ U)] (τ : Representation R Γ V)
    (h_semilin : ∀ (g : Γ) (a : A) (x : V), τ g (a • x) = (j g • a) • τ g x) {y : V}
    (hy : ∀ g : Γ, j g ∈ U → τ g y = y) (h_fixer : fixingSubgroup G (fixedPoints U A) ≤ U) :
    y ∈ span A {x : V | ∀ g : Γ, τ g x = x} := by
  classical
  -- Let `q` run over the cosets of `U' = j⁻¹ U`, and let `Λ` send coefficients `c` to
  -- `∑ q, c q • τ q y`. The vectors `(j q • b)_q`, for `U`-fixed scalars `b`, span all coefficients
  -- and go to invariant vectors; the unit vector at the trivial coset goes to `y`.
  set U' : Subgroup Γ := U.comap j
  have h_fintype : Fintype (Γ ⧸ U') := fintypeOfIndexNeZero ((U.index_comap j).trans_ne
    (mt index_eq_zero_of_relIndex_eq_zero index_ne_zero_of_finite))
  let Λ : (Γ ⧸ U' → A) →ₗ[A] V := (basisFun A _).constr A fun q ↦ τ q.out y
  let χ (q : Γ ⧸ U') : submonoid U A →* A := (toMonoidHom A (j q.out)).domRestrict _
  -- Representatives with the same character differ by an element whose image under `j` fixes
  -- all `U`-fixed scalars, so by an element of `U'`.
  have χ_inj : χ.Injective := by
    intro q r h_eq
    have h_fix : j (q.out⁻¹ * r.out) ∈ fixingSubgroup G (fixedPoints U A) := by
      refine (mem_fixingSubgroup_iff G).mpr fun b hb ↦ ?_
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff]
      simpa [χ] using (DFunLike.congr_fun h_eq ⟨b, hb⟩).symm
    exact out_equiv_out.mp (leftRel_apply.mpr (mem_comap.mpr (h_fixer h_fix)))
  -- Dedekind's lemma: distinct characters are linearly independent.
  have h_span : span A (.range fun (b : submonoid U A) (q : Γ ⧸ U') ↦ χ q b) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom _ A).comp χ χ_inj)
  -- The image of `(j q • b)_q` is the trace `∑ q, τ q (b • y)`, unchanged by left translation.
  have h_trace (b : submonoid U A) (g : Γ) : τ g (Λ fun q ↦ χ q b) = Λ fun q ↦ χ q b := by
    have h_Λ : (Λ fun q ↦ χ q b) = ∑ q : Γ ⧸ U', τ q.out ((b : A) • y) := by
      simp [Λ, χ, h_semilin]
    -- `γ ↦ τ γ (b • y)` is right `U'`-invariant, since `U'` fixes both `b` and `y`
    have h_right_inv : ∀ᵉ (x : Γ) (u ∈ U'), τ (x * u) ((b : A) • y) = τ x ((b : A) • y) := by
      intro x u hu
      have h_b_fixed : j u • (b : A) = b := b.property ⟨j u, hu⟩
      rw [map_mul, Module.End.mul_apply, h_semilin u, h_b_fixed, hy u hu]
    calc τ g (Λ fun q ↦ χ q b) = ∑ q : Γ ⧸ U', τ (g * q.out) ((b : A) • y) := by simp [h_Λ]
      _ = ∑ q : Γ ⧸ U', τ q.out ((b : A) • y) :=
          sum_mul_out U' (fun γ : Γ ↦ τ γ ((b : A) • y)) h_right_inv g
      _ = Λ fun q ↦ χ q b := h_Λ.symm
  have h_one : Λ (single ⟦1⟧ 1) = y := by
    obtain ⟨⟨u, hu⟩, h_out⟩ := mk_out_eq_mul U' 1
    simpa [Λ, h_out] using hy u hu
  -- The vectors `(χ q b)_q` span everything and go to invariants, so `y = Λ (single ⟦1⟧ 1)` is
  -- in the span of the invariants.
  have h_image_le : (span A (.range fun (b : submonoid U A) (q : Γ ⧸ U') ↦ χ q b)).map Λ ≤
      span A {x : V | ∀ g : Γ, τ g x = x} :=
    (map_span_le Λ _ _).mpr (Set.forall_mem_range.mpr fun b ↦ subset_span (h_trace b))
  exact h_image_le ⟨single ⟦1⟧ 1, h_span.ge Submodule.mem_top, h_one⟩

end GaloisDescentSpan

/-!
## Hilbert 90, Kummer cocycles and their cup products

`Ωˣ` is written additively (`New.DiscreteUnits`), so `n • a` is `a ^ n` and `g a - a` is `g a / a`;
`New.unitsModule Γ` is `Ωˣ` as a discrete `Γ`-module, with the action `New.unitsRep`. `New.Z1` of a
trivial module consists of the continuous homomorphisms.
-/

namespace New

open _root_.DFunLike _root_.Set _root_.Submodule _root_.DistribSMul _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.QZChar _root_.IntermediateField _root_.GRHReadable.New.Period _root_.GRHReadable.New.DiscreteModule _root_.NeZero

variable {Γ K Ω : Type _} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (f : Z1 (unitsRep (Γ := Γ) (Ω := Ω)))

include K

/-- Hilbert's Theorem 90. Let `Γ` act on `Ω` as the Galois group of `Ω / K` (`New.IsProGalois`).
Every continuous 1-cocycle `f` of `Γ` with values in `Ωˣ` is a coboundary: `f g = g m / m` for some
`m`, written additively as `unitsRep g m - m`. -/
lemma hilbert90_unitsRep : ∃ m : DiscreteUnits Ω, ∀ g : Γ, f.val g = unitsRep g m - m := by
  obtain ⟨hf_cont, hf_cocycle⟩ : Continuous f.val ∧
      ∀ g h : Γ, f.val (g * h) = f.val g + unitsRep g (f.val h) := f.property
  -- The continuous map `f` to a discrete space is constant on an open normal subgroup `U`. (The
  -- lemma is stated for maps on `Γ × Y`; here the second factor `Y = Γ` is not used.)
  obtain ⟨U, hU_const⟩ := exists_openNormalSubgroup_apply_eq (Y := Γ) hf_cont.fst'
  have hU (u : Γ) (hu : u ∈ U) : f.val u = 0 :=
    (hU_const u hu 1).trans (by simpa using hf_cocycle 1 1)
  -- The action `x ↦ f g * g • x` on `Ω` is semilinear, and `U` fixes `1`.
  let τ : Representation ℤ Γ Ω :=
    { toFun g := ((f.val g).toMul : Ω) • toLinearMap ℤ Ω g
      map_one' := by aesop
      map_mul' := by simp [ext_iff, hf_cocycle, mul_smul] }
  have τ_smul (g : Γ) (c y : Ω) : τ g (c • y) = (g • c) • τ g y := by simp [τ, field]
  have τ_one_of_mem (g : Γ) (hg : g ∈ (U : Subgroup Γ)) : τ g 1 = 1 := by simp [τ, hU g hg]
  -- By Galois descent a vector fixed by `U` lies in the `Ω`-span of the `τ`-invariant vectors. So
  -- there is an invariant `x ≠ 0`, and `f g * g • x = x` makes `f` the coboundary of `x⁻¹`.
  have one_mem : (1 : Ω) ∈ span Ω {y : Ω | ∀ g : Γ, τ g y = y} :=
    mem_span_fixed (MonoidHom.id Γ) τ τ_smul τ_one_of_mem
      (fixingSubgroup_fixedFieldOf (U : Subgroup Γ)).le
  obtain ⟨x, hx, hx0⟩ : ∃ x : Ω, (∀ g : Γ, τ g x = x) ∧ x ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((mem_bot Ω).mp (mem_span.mp one_mem ⊥ h))
  refine ⟨-DiscreteUnits.ofNeZero x hx0, fun g ↦ ?_⟩
  -- In `Ω` the goal reads `f g = x / g • x`.
  have h_val : ((f.val g).toMul : Ω) = x / g • x :=
    (eq_div_iff ((smul_ne_zero_iff_ne g).mpr hx0)).mpr (hx g)
  simpa [DiscreteUnits.ext_iff, field] using h_val

end New

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

section CyclicNorm

namespace New

open _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.DiscreteModule _root_.Algebra _root_.IsGalois _root_.Function _root_.Quotient _root_.QuotientGroup _root_.MulSemiringAction

variable {Γ K Ω L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Field L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω]

open _root_.LinearMap _root_.Mathlib.Tactic.LinearCombination _root_.GRHReadable.New.QZ _root_.Submodule _root_.Group

attribute [local instance low] Fintype.ofFinite

/-- Let `f` be an injective homomorphism from a finite group `Q` to `ℚ/ℤ` (written
multiplicatively). There is `γ` in `Q` such that the carry of `f q` and `f γ` is `0` for `q = 1` and
`1` for every other `q`: take for `γ` the element whose value has the largest representative in
`[0, 1)`. -/
lemma exists_carry_eq_one_sub_ite {Q : Type*} [Group Q] [Finite Q] [DecidableEq Q]
    (f : Q →* Multiplicative QZ) (hf : Injective f) :
    ∃ γ : Q, ∀ q : Q, carry (f q).toAdd (f γ).toAdd = 1 - if q = 1 then 1 else 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Q, ∀ q : Q, (f q).toAdd.fracRep ≤ (f γ).toAdd.fracRep :=
    Finite.exists_max fun q ↦ (f q).toAdd.fracRep
  refine ⟨γ, fun q ↦ ?_⟩
  -- Both sides are integers, and by the choice of `γ` they differ by less than `1`.
  have hγ_q : (f (q * γ)).toAdd.fracRep ≤ (f γ).toAdd.fracRep := hγ (q * γ)
  suffices h_abs : |carry (f q).toAdd (f γ).toAdd - (1 - if q = 1 then 1 else 0)| < 1 from
    sub_eq_zero.mp (Int.abs_lt_one_iff.mp h_abs)
  qify
  grind [mul_eq_right, QZ.fracRep, Equiv.injective, toAdd_mul]

include K in
/-- Hilbert 90 for functions on cosets: for an open subgroup `U` of `Γ`, every continuous
1-cocycle with values in the functions `Γ ⧸ U → Ωˣ` is a coboundary. By Shapiro's lemma this is
Hilbert 90 for `U`. -/
lemma hilbert90_funModule (U : OpenSubgroup Γ)
    (F : Z1 ((unitsModule Γ).funModule U.toSubgroup).ρ) :
    ∃ n : ((unitsModule Γ).funModule U.toSubgroup).V,
      ∀ g : Γ, F.val g = ((unitsModule Γ).funModule U.toSubgroup).ρ g n - n :=
  (hilbert90_unitsRep ((unitsModule Γ).shapiroZ1 U F)).elim (shapiro_H1 U F)

end New

end CyclicNorm

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.KummerFiniteness
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Index of l-th powers in a local field and finiteness of Kummer 1-cocycles

Let `L` be a local field with ring of integers `O`. `New.IsLocalGalois Γ L A` makes `Γ` the absolute
Galois group of `L`, acting on an algebraic closure `Ω` and stabilising its valuation ring `A`; then
`O = A ∩ L` is `New.valRingBelow L A`, a discrete valuation ring with finite residue field. Absolute
values `|x|` are the multiplicative valuation `A.valuation x`. This file counts the `l`-th power
classes in `Lˣ` and deduces the number of continuous 1-cocycles `Γ → Ωˣ` killed by `n`.

## Main definitions and results

* `New.cokerKerIndex_local_units`: `#(Lˣ / Lˣ ^ l) / #μ_l(L) = l · #(O / l)`.
* `New.IsLocalGalois.card_kummer_cocycles`: there are `n² · #(O / n)` continuous 1-cocycles
  `Γ → Ωˣ` killed by `n`; `New.IsLocalGalois.card_ker_natCast_Z1_unitsModule` and
  `New.IsLocalGalois.finite_ker_natCast_Z1_unitsModule` state the count and the finiteness apart.
* `New.IsLocalGalois.finite_Z1`: a finite discrete `Γ`-module has finitely many continuous
  1-cocycles.

Notions from other files:
* `New.cokerKerIndex`: `#coker / #ker` of a linear map, a rational number that is `0` if either
  group is infinite.
* `New.DiscreteModule`: a discrete `Γ`-module over `R`: an `R`-module with the discrete topology
  and a continuous `R`-linear action of the topological group `Γ`.
* `New.Z1 ρ`: the continuous 1-cocycles of the representation `ρ`; `New.unitsModule Γ` is `Ωˣ`,
  written additively, as a discrete `Γ`-module.

## Relation to the literature

Known; see `Lib.ClassField.LocalDuality.CrystallineDuality` for sources.
-/

/-!
## The index of l-th powers in the multiplicative group

It rests on a form of Hensel's lemma for l-th roots, proved first in the algebraic closure and then
descended by Galois invariance.
-/

section LocalPowerIndex

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Polynomial _root_.Valuation _root_.IsLocalRing _root_.Function.Exact _root_.Module _root_.LinearMap

/-- In a local field `L` with absolute Galois group `Γ` (`New.IsLocalGalois Γ L A`), the quotient of
the integers `O = New.valRingBelow L A` by a nonzero principal ideal is finite. -/
lemma New.IsLocalGalois.finite_quotient_span_singleton {Γ L Ω : Type} [Group Γ]
    [TopologicalSpace Γ] [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω]
    {A : ValuationSubring Ω} (hLocal : IsLocalGalois Γ L A) {x : valRingBelow L A} (hx : x ≠ 0) :
    Finite (valRingBelow L A ⧸ span {x}) := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow L A) := hLocal.isDiscreteValuationRing
  have h_residue : Finite (ResidueField (valRingBelow L A)) := hLocal.finite_residue
  -- The ideal is a power of the maximal ideal, whose quotient is finite.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, span {x} = maximalIdeal (valRingBelow L A) ^ k :=
    exists_maximalIdeal_pow_eq_of_principal _ inferInstance (span {x})
      (span_singleton_eq_bot.ne.mpr hx)
  exact finite_quotient_iff.mpr ⟨k, hk.ge⟩

/-- Let `A` be a valuation subring of `Ω` and `L → Ω` a field embedding. An `l`-th root of unity
`u` in `L` with `|u - 1| < |l|` (for the valuation of `A`) is `1`. -/
lemma New.eq_one_of_pow_eq_one_of_valuation_sub_lt {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {A : ValuationSubring Ω} {l : ℕ} {u : L} (h_pow : u ^ l = 1)
    (h_close : A.valuation (algebraMap L Ω u - 1) < A.valuation l) : u = 1 := by
  simpa using eq_of_pow_eq_one_of_val_sub_lt (x := algebraMap L Ω u)
    (by rw [← map_pow, h_pow, map_one]) (one_pow l) h_close

end LocalPowerIndex

/-!
## Kummer count and finiteness of continuous 1-cocycles

`New.DiscreteUnits` is Ωˣ written additively, `New.unitsModule` the same as a discrete Γ-module, and
`New.Z1` the module of continuous 1-cocycles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p

Let `Ω` be an algebraic closure of a number field `K` and `Γ` its Galois group. A place of `Ω` is a
valuation subring `A` of `Ω` (the type `ClosurePlace`), and `New.IsPlaceOver A v` says that it lies
over the prime `v` of `K`.

`New.decompGroup Γ A` is the stabiliser of `A`, `New.Gp p` is `Gal(ℚ̄_p/ℚ_p)`, and `New.intQpBar p`
is the valuation ring of `ℚ̄_p`. Every place above `p` is induced by an embedding `Ω → ℚ̄_p`, and
the decomposition group then embeds as an open subgroup of `New.Gp p`, acting as the Galois group
over the completion at `v`.

## Main definitions and results

* `New.Period.isLocalGalois_of_isOpenEmbedding`: let `j` be an open embedding of a group in
  `Gal(ℚ̄_p/ℚ_p)`. Then the group is the absolute Galois group of the subfield of `ℚ̄_p` fixed by
  the image of `j`.
* `New.exists_comap_intQpBar_eq`: every place of an algebraic closure of `ℚ` above `p` is induced by
  an embedding in `ℚ̄_p`.
* `New.IsCompletionEmb`: the decomposition group of `A` acts on `ℚ̄_p` as the Galois group over the
  completion at `v`, compatibly with an embedding `j : Ω → ℚ̄_p` that induces `A`.
* `New.IsPlaceOver.exists_isCompletionEmb`: such data exist for every place `A` of `Ω` over `v`.
* `New.IsPlaceOver.isLocalGalois_and_residueCard_eq_and_isUniformiser`: the fixed field is local
  (`New.IsLocalGalois`), with the same residue order, and uniformisers of `K` remain uniformisers.
* `New.IsPlaceOver.ramification_in_tower`: ramification index and residue degree in a finite
  extension of `K`.

Notions from other files:
* `New.IsLocalGalois Γ K A`: `Γ` acts as the profinite Galois group of the algebraically closed
  field `Ω` over `K` and stabilises the valuation ring `A`, and `A ∩ K` (`New.valRingBelow`) is a
  discrete valuation ring with finite residue field.
* `New.PadicField F p`: a normed field `F` that is a normed algebra over `ℚ_p`, not necessarily
  complete.
* `New.residueCard K A`: the number of elements of the residue field of the valuation ring of `K`
  induced by `A` (zero if infinite).
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.ordRat K A`: the order normalised on `K`: a chosen additive f : Ω^× → ℚ with n f(x) = a
  exactly when x^n and π^a have equal valuation, for uniformisers π of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

namespace New

/-!
## Decomposition groups above p as open subgroups of the Galois group of ℚ_p
-/

/-!
## Places of number fields from p-adic embeddings

`New.placeOfEmb σ` is the prime induced by an embedding `σ`, and `New.LocField v` is the completion
at `v`.
-/

section CompletionEmbedding

open _root_.Valued _root_.Valuation _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.Fact

/-- A number field K together with a chosen embedding into the fixed algebraic closure `New.Ω`
of ℚ, given as an algebra structure. -/
class EmbeddedNumberField (K : Type*) [Field K] extends NumberField K, Algebra K Ω

end CompletionEmbedding

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.CayleyChart
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cayley chart and an explicit Haar measure on the unitary group U(J)

For a hermitian involution J, this file builds an explicit Haar measure on the unitary group
`New.U J` through the Cayley chart and shows how it transforms. The Jacobians of the chart are
computed from the logarithmic derivative `Φᴴ J dΦ`, with real coordinates on skew-hermitian
matrices.

## Main definitions and results

* `New.logDerivU`: the form `Φᴴ J dΦ` of a map `Φ` to `New.U J`; it is skew-hermitian
  (`New.conjTranspose_logDerivU`).
* `New.HasGaussianIntegral.measurePreserving`,
  `New.HasGaussianIntegral.exists_measurePreserving_equiv`: a linear isomorphism that matches the
  forms of two volumes normalised by `New.HasGaussianIntegral` preserves measure.
* `New.cayleyChart`: the chart y ↦ 2 (1 - X)⁻¹ - 1, X = J⁻¹ (`New.skewOfReal` y) / 2, which is
  (1 + X)(1 - X)⁻¹ where 1 - X is invertible; its density is `New.cayleyDensity`.
* `New.haarU`, `New.lintegral_eq_cayleyChart`: the measure, and integrals against it in the chart.
* `New.cayleyChart_jacobian`: the Jacobian of q ↦ a · cayleyChart J (y q) · b.
* `New.measurePreserving_haarU`: maps g ↦ a g b of unitary groups, for suitable a and b, preserve
  `New.haarU`. It follows that `New.haarU` is a Haar measure.

Notions from other files:

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices: the imaginary
  parts of the diagonal entries, and orthonormal coordinates of one entry in each pair off it.
* `New.HasGaussianIntegral a q`: the volume gives `exp (-t * q)` the integral `(π / t) ^ a` for
  all `t > 0`.

## Relation to the literature

Part of a known result: the Haar measure of U(J) in Cayley coordinates.
-/

noncomputable section

namespace New

/-!
## Skew coordinates, U(J) as a closed set, and determinants

* `New.isClosedEmbedding_U`, `New.continuous_U_iff_matrix`: U(J) has the topology of a closed set of
  matrices.
-/

/-! ## The logarithmic derivative, Jacobians of congruences, measure-preserving maps -/

section LogDerivative

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Module _root_.Matrix.Module _root_.Real _root_.Complex _root_.LinearMap _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.IsHermitianInvolution

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {V W : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Φ : V → U J) (p : V)

/-! ### The logarithmic derivative -/

variable {Φ p} [IsHermitianInvolution J] [FiniteDimensional ℝ W]

/-- Let J be a hermitian involution and Φ : V → U(J) differentiable at p. Then the value
Φ(p)ᴴ J dΦ_p(v) of `logDerivU Φ p` is skew-hermitian. -/
theorem conjTranspose_logDerivU (h_diff : DifferentiableAtU Φ p) (v : V) :
    (logDerivU Φ p v)ᴴ = -logDerivU Φ p v := by
  -- Differentiate the constant function `Φᴴ * J * Φ = J` by the product rule.
  let g (x : V) : Matrix n n ℂ := Φ x
  let D : Matrix n n ℂ := fderiv ℝ g p v
  have h_const : (fun x : V ↦ star (g x) * J * g x) = fun _ : V ↦ J :=
    funext fun x ↦ mem_U.1 (Φ x).property
  have h_product :
      fderiv ℝ (fun x : V ↦ star (g x) * J * g x) p v = (g p)ᴴ * J * D + Dᴴ * J * g p := by
    rw [((h_diff.hasFDerivAt.star.mul_const' J).fun_mul' h_diff.hasFDerivAt).fderiv]
    simp [g, D, star]
  have h_deriv : (g p)ᴴ * J * D + Dᴴ * J * g p = 0 := by simp [← h_product, h_const]
  simpa [logDerivU, g, D, isHermitian.eq, mul_assoc, eq_neg_iff_add_eq_zero, add_comm] using h_deriv

/-! ### Determinants -/

/-- The determinant of a block lower triangular map `T` of `V × W` is the product of the
determinants of its diagonal blocks: `A` gives the first component of `T (v, w)` from `v` alone,
and `B` gives the second component of `T (0, w)`. -/
theorem Haar.det_eq_mul_of_fst_eq_of_snd_eq [FiniteDimensional ℝ V]
    {T : End ℝ (V × W)} (A : End ℝ V) (B : End ℝ W)
    (hA : ∀ v : V × W, (T v).1 = A v.1) (hB : ∀ w : W, (T (0, w)).2 = B w) :
    T.det = A.det * B.det := by
  -- In a product basis the matrix of `T` is block lower triangular with diagonal blocks `A`, `B`.
  let bV := finBasis ℝ V
  let bW := finBasis ℝ W
  have h_blocks : toMatrix (bV.prod bW) (bV.prod bW) T = fromBlocks (toMatrix bV bV A) 0
      (toMatrix bV bW (snd ℝ V W ∘ₗ T ∘ₗ inl ℝ V W)) (toMatrix bW bW B) := by
    simp [← ext_iff, toMatrix_apply, hA, hB]
  simp [← det_toMatrix (bV.prod bW), h_blocks]

variable [FiniteDimensional ℝ V]

variable [MeasureSpace V] [BorelSpace V] [(volume (α := V)).IsAddHaarMeasure] [MeasureSpace W]
  [BorelSpace W] [(volume (α := W)).IsAddHaarMeasure]
  {a b : ℝ} {q : V → ℝ} {q' : W → ℝ} [h_gauss : HasGaussianIntegral (V := V) a q]

/-- If the volumes of two finite-dimensional real spaces are additive Haar measures, then so is
their product. -/
instance instIsAddHaarMeasureProdVolume_solutions : (volume (α := V × W)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure W)

/-- If the volume on V is Gaussian-normalised for q with exponent a, then the volume on m × n
matrices over V is so for the sum of q over the entries, with exponent a n m. -/
instance instHasGaussianIntegralMatrixHMulRealCastCardSumUniv {m : Type} [Fintype m] :
    HasGaussianIntegral (V := Matrix m n V) (a * card n * card m) fun x : Matrix m n V ↦
      ∑ i : m, ∑ j : n, q (x i j) :=
  h_gauss.pi.pi

/-! ### The scalar circle, and volumes normalised by a Gaussian -/

include h_gauss

/-- Suppose `∫ exp (-t q) = (π / t) ^ a` on `V` and `∫ exp (-t q') = (π / t) ^ b` on `W` for all
`t > 0` (`HasGaussianIntegral`). A linear isomorphism `e` with `q' ∘ e = q` preserves the volume. -/
theorem HasGaussianIntegral.measurePreserving (e : V ≃ₗ[ℝ] W)
    [h_gauss' : HasGaussianIntegral b q'] (he : ∀ x : V, q' (e x) = q x) :
    MeasurePreserving e := by
  -- The image of the volume under `e` is invariant and gives the Gaussian of `q'` the integral `1`,
  -- so it is the volume of `W` by the uniqueness of Haar measure.
  have h_emb : Topology.IsClosedEmbedding e.toLinearMap := isClosedEmbedding_of_injective e.ker
  refine ⟨h_emb.measurable, addHaar_eq_of_integral_eq_one (f := fun y ↦ rexp (-π * q' y)) ?_ ?_⟩
  · simpa using h_gauss'.integral_exp_eq pi_pos
  · exact (h_emb.integral_map _).trans (by simpa [he] using h_gauss.integral_exp_eq pi_pos)

/-- Suppose `∫ exp (-t q) = (π / t) ^ a` on `V` for all `t > 0` (`HasGaussianIntegral a q`), and
`V` has the dimension of the real `n × n` matrices. A linear map `f` from these matrices to `V`
with `q (f y) = ∑ i, ∑ j, y i j ^ 2` is invertible, and its inverse preserves the volume. -/
theorem HasGaussianIntegral.exists_measurePreserving_equiv (f : Matrix n n ℝ →ₗ[ℝ] V)
    (hf : ∀ y : Matrix n n ℝ, q (f y) = ∑ i : n, ∑ j : n, y i j ^ 2)
    (h_rank : finrank ℝ (Matrix n n ℝ) = finrank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] Matrix n n ℝ, MeasurePreserving e ∧ ⇑e.symm = f := by
  -- If `f y = 0`, then `∑ y i j ^ 2 = q 0 = q (f 0) = 0`.
  have f_inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ext ?_
    have h_sum : ∑ i : n, ∑ j : n, y i j ^ 2 = 0 := by simpa [← hy, hf] using hf 0
    simpa [Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg] using h_sum
  let e : Matrix n n ℝ ≃ₗ[ℝ] V := f.linearEquivOfInjective f_inj h_rank
  exact ⟨e.symm, measurePreserving _ fun x ↦ (hf (e.symm x)).symm.trans
    (congrArg q (e.apply_symm_apply x)), rfl⟩

end LogDerivative

/-!
## The Cayley chart and the Haar measure on U(J)

* `New.Haar.lintegral_chart_rotate_le`: an injective parametrisation, rotated by a generic scalar,
  integrates to at most the full integral.

No chart is assumed to cover almost all of U(J). Instead, rotating by a generic scalar e^{it} moves
almost all points of any parametrisation into the Cayley chart.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (l : n → ℤ) (J g : Matrix n n ℂ)

/-! ### The Lie algebra and the exponential map -/

/-! ### Parameters and weights -/

/-- The gap `500 n³ + A`, where `n` is the number of indices. -/
abbrev gapThreshold (n : Type*) [Fintype n] (A : ℕ) : ℕ := 500 * Fintype.card n ^ 3 + A

/-! ### The compact subgroup -/

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

/-- The vector `l = 2λ` is a parameter for the signs `ε` with gap `500 n³ + A`. -/
abbrev HasLargeGap (A : ℕ) : Prop := l.HasGap (gapThreshold n A)

end HCParam

export HCParam (HasGap lowestKType )

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coordinates for the Gram map

Let `J` be a hermitian matrix. The Gram map sends a tuple of vectors, the columns of a complex
matrix `Y`, to the hermitian matrix `T = Yᴴ J Y`. Tuples carry Lebesgue measure `dY`, and hermitian
matrices the product `dT` of the Lebesgue measures of the entries on and above the diagonal.

* `New.joinCols`, `New.joinCol`: joining two groups of columns into one matrix; this preserves
  volume (`New.measurePreserving_joinCols`, `New.measurePreserving_joinCol`).
* `New.hermOfReal`, `New.gramCoords`: real coordinates on hermitian matrices, and the Gram map in
  these coordinates.
* `New.lintegral_eq_skewOfReal_add_hermOfReal`: Lebesgue measure on matrices `Z = S + T / 2` of size
  `n`, with `S` skew-hermitian and `T` hermitian, is `2 ^ (-n) dS dT`.
* `New.exists_measurePreserving_hermBlocks`, `New.exists_measurePreserving_hermCorner`: cutting a
  hermitian matrix into the corresponding blocks preserves volume.

Notions from other files:
* `New.skewOfReal`: the skew-hermitian matrix with given real coordinates, normalised so that
  Lebesgue measure in the coordinates is that of the entries on and above the diagonal.
* `New.skewCoords`: the real-linear left inverse of `New.skewOfReal`, inverse to it on
  skew-hermitian matrices.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Filter _root_.Topology

variable {ι n n₁ n₂ : Type}

/-! ### Columns and transposes -/

/-- Joining two groups of complex columns (`joinCols`) preserves Lebesgue measure. -/
theorem measurePreserving_joinCols [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
    (e : n₁ ⊕ n₂ ≃ n) : MeasurePreserving (joinCols (ι := ι) e) := by
  classical
  have h_norm (p : Matrix ι n₁ ℂ × Matrix ι n₂ ℂ) :
      ∑ a : ι, ∑ b : n, ‖joinCols e p a b‖ ^ 2 =
        ∑ a : ι, ∑ b : n₁, ‖p.1 a b‖ ^ 2 + ∑ a : ι, ∑ b : n₂, ‖p.2 a b‖ ^ 2 := by
    simp [joinCols, ← e.sum_comp, Finset.sum_add_distrib]
  have : IsAddHaarMeasure (volume : Measure (Matrix ι n₁ ℂ × Matrix ι n₂ ℂ)) :=
    prod.instIsAddHaarMeasure _ _
  exact HasGaussianIntegral.measurePreserving _ h_norm

/-- Reading a vector as a matrix with one column (`toCol`) preserves volume. -/
theorem measurePreserving_toCol (κ R : Type) [Fintype κ] [TopologicalSpace R] [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] : MeasurePreserving (toCol κ R) :=
  volume_preserving_pi fun _ ↦ (volume_preserving_funUnique Unit R).symm

/-- A vector and a real number as a one-column matrix and a one-by-one matrix. -/
def toCorner (κ : Type) : ((κ → ℂ) × ℝ) ≃ₜ Matrix κ Unit ℂ × Matrix Unit Unit ℝ :=
  (toCol κ ℂ).prodCongr ((Homeomorph.funUnique Unit ℝ).symm.trans (toCol Unit ℝ))

theorem measurePreserving_toCorner [Fintype n] : MeasurePreserving (toCorner n) :=
  (measurePreserving_toCol n ℂ).prod
    ((measurePreserving_toCol Unit ℝ).comp (volume_preserving_funUnique Unit ℝ).symm)

/-- Adjoining a complex vector as a further column (`joinCol`) preserves Lebesgue measure. -/
theorem measurePreserving_joinCol [Fintype ι] [Fintype n] [Fintype n₁] (e : n₁ ⊕ Unit ≃ n) :
    MeasurePreserving (joinCol (ι := ι) e) :=
  (measurePreserving_joinCols e).comp ((MeasurePreserving.id _).prod (measurePreserving_toCol ι ℂ))

/-- The inverse of `toCorner` reads off the column and the single entry of the corner. -/
theorem toCorner_symm_apply {κ : Type} (B : Matrix κ Unit ℂ) (D : Matrix Unit Unit ℝ) :
    (toCorner κ).symm (B, D) = (fun a : κ ↦ B a (), D () ()) := rfl

/-- On the matrices without columns, which form a single point, the volume is the unit mass. -/
theorem volume_eq_dirac_of_isEmpty [Fintype ι] [Fintype n] {R : Type} [MeasureSpace R]
    [SigmaFinite (volume : Measure R)] [IsEmpty n] (Y : Matrix ι n R) : volume = dirac Y := by
  refine ext_iff_singleton.2 fun Z ↦ ?_
  rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty Z), measure_univ (μ := dirac Y)]
  exact (pi_univ _).trans (Finset.prod_eq_one fun _ _ ↦ pi_empty_univ _)

/-- The conjugate transpose preserves Lebesgue measure on complex matrices. -/
theorem measurePreserving_conjTranspose [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n] :
    MeasurePreserving fun b : Matrix ι n ℂ ↦ bᴴ := by
  have h_norm (b : Matrix ι n ℂ) :
      ∑ a : n, ∑ i : ι, ‖bᴴ a i‖ ^ 2 = ∑ i : ι, ∑ a : n, ‖b i a‖ ^ 2 := by
    simpa using Finset.sum_comm
  let e : Matrix ι n ℂ ≃ₗ[ℝ] Matrix n ι ℂ :=
    { conjTransposeAddEquiv ι n ℂ with map_smul' := by simp [star_trivial] }
  exact HasGaussianIntegral.measurePreserving e h_norm

section Hermitian

variable [Fintype ι] [DecidableEq n]

/-! ### Measurability and linear changes of variables -/

/-- Substitution by an invertible real linear map `T` in an integral against an additive Haar
measure: the Jacobian is `|det T|`. -/
theorem lintegral_eq_abs_det_mul_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {T : V →ₗ[ℝ] V} (hT : T.det ≠ 0) {K : V → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ y : V, K y ∂μ = ENNReal.ofReal |T.det| * ∫⁻ y : V, K (T y) ∂μ := by
  have h_map : ∫⁻ y : V, K (T y) ∂μ = ENNReal.ofReal |T.det⁻¹| * ∫⁻ y : V, K y ∂μ := by
    rw [← lintegral_map hK T.continuous_of_finiteDimensional.measurable,
      map_linearMap_addHaar_eq_smul_addHaar μ hT, lintegral_smul_measure, smul_eq_mul]
  rw [h_map, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hT]
  simp

/-- Substitution `y ↦ P y Q` in an integral over complex matrices, for invertible `P` and `Q`: the
Jacobian is `|det P| ^ (2 |n|) |det Q| ^ (2 |ι|)`. -/
theorem lintegral_eq_det_mul_comp_mul_mul [Fintype n]
    [DecidableEq ι] {P : Matrix ι ι ℂ} {Q : Matrix n n ℂ}
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) {K : Matrix ι n ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ y : Matrix ι n ℂ, K y =
      ‖P.det‖ₑ ^ (2 * card n) * ‖Q.det‖ₑ ^ (2 * card ι) * ∫⁻ y : Matrix ι n ℂ, K (P * y * Q) := by
  let L : Matrix ι n ℂ →ₗ[ℝ] Matrix ι n ℂ := mulRightLinearMap ι ℝ Q ∘ₗ mulLeftLinearMap n ℝ P
  have h_det : L.det = ‖P.det‖ ^ (2 * card n) * ‖Q.det‖ ^ (2 * card ι) :=
    det_mulLeft_mulRight_real P Q
  have h_ne : L.det ≠ 0 := h_det.trans_ne (by positivity)
  simp [lintegral_eq_abs_det_mul_comp volume h_ne hK, h_det, L, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow]

/-! ### Hermitian coordinates -/

/-- For a hermitian `J`, the hermitian matrix with the real coordinates `gramCoords J Y` is the
Gram matrix `Yᴴ J Y`. -/
theorem hermOfReal_gramCoords {J : Matrix ι ι ℂ} (hJ : J.IsHermitian) (Y : Matrix ι n ℂ) :
    hermOfReal (gramCoords J Y) = Yᴴ * J * Y := by
  have h_skew : (I • (Yᴴ * J * Y))ᴴ = -(I • (Yᴴ * J * Y)) := by
    simp [conjTranspose_smul, hJ.eq, Matrix.mul_assoc]
  simp [hermOfReal, gramCoords, skewOfReal_skewCoords h_skew, smul_smul]

/-- The derivative of the Gram matrix `σᴴ J σ` of a differentiable family `σ` of matrices is
`σᴴ J dσ + dσᴴ J σ`, read in the coordinates of `gramCoords`. -/
theorem hasFDerivAt_gramCoords {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DecidableEq ι] (J : Matrix ι ι ℂ) {σ : V → Matrix ι ι ℂ} {σ' : V →L[ℝ] Matrix ι ι ℂ} {t : V}
    (hσ : HasFDerivAt σ σ' t) : ∃ D : V →L[ℝ] Matrix ι ι ℝ,
      HasFDerivAt (fun x : V ↦ gramCoords J (σ x)) D t ∧
      ∀ v : V, D v = skewCoords (I • ((σ t)ᴴ * J * σ' v + (σ' v)ᴴ * J * σ t)) :=
  -- the product rule, followed by the linear map `skewCoords`
  ⟨_, skewCoords.toContinuousLinearMap.hasFDerivAt.comp t
    (((hσ.star.mul_const' J).mul' hσ).const_smul I), fun _ ↦ rfl⟩

/-- The Gram map `Y ↦ Yᴴ J Y` on square matrices, read in the real coordinates of
`gramCoords`, is continuously differentiable. -/
theorem contDiff_gramCoords [DecidableEq ι] (J : Matrix ι ι ℂ) :
    ContDiff ℝ 1 (gramCoords J : Matrix ι ι ℂ → Matrix ι ι ℝ) := by
  have h_star : ContDiff ℝ 1 fun Y : Matrix ι ι ℂ ↦ Yᴴ := (starL' ℝ).contDiff
  exact skewCoords.toContinuousLinearMap.contDiff.comp
    (((h_star.mul contDiff_const).mul contDiff_id).const_smul I)

/-- The isomorphism `(t, s) ↦ S + T / 2` onto the complex matrices, where `S` is the skew-hermitian
matrix with coordinates `s` and `T` the hermitian matrix with coordinates `t`. The inverse reads
`T = Z + Zᴴ` and `S = (Z - Zᴴ) / 2`. -/
def skewAddHerm : (Matrix n n ℝ × Matrix n n ℝ) ≃ₗ[ℝ] Matrix n n ℂ where
  toFun p := skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1
  invFun Z := (skewCoords (I • (Z + Zᴴ)), skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ)))
  map_add' p q := by simp [hermOfReal, smul_add, add_add_add_comm]
  map_smul' c p := by simp [hermOfReal, smul_comm c]
  left_inv p := by
    have hZ : (skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1)ᴴ =
        -skewOfReal p.2 + (2⁻¹ : ℂ) • hermOfReal p.1 := by simp [conjTranspose_smul]
    refine Prod.ext ((congrArg skewCoords ?_).trans (skewCoords_I_smul_hermOfReal p.1))
      ((congrArg skewCoords ?_).trans (skewCoords_skewOfReal p.2))
    all_goals
      rw [hZ]
      module
  right_inv Z := by
    have h_herm : (I • (Z + Zᴴ))ᴴ = -(I • (Z + Zᴴ)) := by simp [conjTranspose_smul, add_comm]
    have h_skew : ((2⁻¹ : ℂ) • (Z - Zᴴ))ᴴ = -((2⁻¹ : ℂ) • (Z - Zᴴ)) := by
      simp [conjTranspose_smul, ← smul_neg]
    change skewOfReal (skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ))) +
      (2⁻¹ : ℂ) • hermOfReal (skewCoords (I • (Z + Zᴴ))) = Z
    simp only [hermOfReal, skewOfReal_skewCoords h_herm, skewOfReal_skewCoords h_skew,
      smul_smul (-I), neg_mul, I_mul_I, neg_neg, one_smul]
    module

theorem skewAddHerm_apply (t s : Matrix n n ℝ) :
    skewAddHerm (t, s) = skewOfReal s + (2⁻¹ : ℂ) • hermOfReal t := rfl

theorem skewAddHerm_symm_apply (Z : Matrix n n ℂ) :
    skewAddHerm.symm Z = (skewCoords (I • (Z + Zᴴ)), skewCoords ((2⁻¹ : ℂ) • (Z - Zᴴ))) := rfl

omit [DecidableEq n] in
/-- Scaling the entries of a real matrix by numbers `c a b` is a linear map with determinant
`∏ c a b`. -/
theorem exists_linearMap_scale_entries [Fintype n] (c : n → n → ℝ) :
    ∃ T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ,
      (∀ (y : Matrix n n ℝ) (a b : n), T y a b = c a b * y a b) ∧
      T.det = ∏ a : n, ∏ b : n, c a b := by
  let L (a : n) : (n → ℝ) →ₗ[ℝ] n → ℝ :=
    LinearMap.pi fun b : n ↦ (c a b • LinearMap.id) ∘ₗ LinearMap.proj b
  refine ⟨LinearMap.pi fun a : n ↦ L a ∘ₗ LinearMap.proj a,
    fun y a b ↦ rfl, (LinearMap.det_pi _).trans ?_⟩
  simp [L, LinearMap.det_pi]

/-- The squared norms of the entries of `skewAddHerm (t', s')` in terms of `t` and `s`, when `t'`
and `s'` are `t` and `s` multiplied by `2 / d` and `1 / d` entrywise, with `d = 1` on the diagonal
and `d = √2` off it. -/
theorem norm_sq_skewAddHerm_of_scale {t s t' s' : Matrix n n ℝ}
    (ht : ∀ a b : n, t' a b = 2 / (if a = b then 1 else √2) * t a b)
    (hs : ∀ a b : n, s' a b = 1 / (if a = b then 1 else √2) * s a b) (a b : n) :
    ‖skewAddHerm (t', s') a b‖ ^ 2 = ((t a b + t b a + s a b - s b a) ^ 2 +
      (s a b + s b a + t b a - t a b) ^ 2) / 4 := by
  obtain rfl | hab := eq_or_ne a b
  · simp [skewAddHerm_apply, ht, hs, hermOfReal, skewOfReal, Complex.sq_norm, normSq_apply]
    ring
  · simp [skewAddHerm_apply, ht, hs, hermOfReal, skewOfReal, Complex.sq_norm, normSq_apply, hab,
      hab.symm, field]
    ring

variable [Fintype n]

/-- The isomorphism `skewAddHerm`, `(t, s) ↦ S + T / 2`, onto the complex matrices of size `n`
has Jacobian `2 ^ (-n)`; here `S` is the skew-hermitian matrix with coordinates `s` and `T` the
hermitian one with coordinates `t`. -/
theorem lintegral_eq_comp_skewAddHerm {K : Matrix n n ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ Z : Matrix n n ℂ, K Z =
      (2 ^ card n)⁻¹ * ∫⁻ p : Matrix n n ℝ × Matrix n n ℝ, K (skewAddHerm p) := by
  -- After scaling the entries of `t` by `2 / d` and those of `s` by `1 / d`, with `d = 1` on the
  -- diagonal and `d = √2` off it, the map is an isometry for the sums of squares of the entries.
  let d (a b : n) : ℝ := if a = b then 1 else √2
  obtain ⟨T₁, hT₁, hT₁_det⟩ := exists_linearMap_scale_entries fun a b : n ↦ 2 / d a b
  obtain ⟨T₂, hT₂, hT₂_det⟩ := exists_linearMap_scale_entries fun a b : n ↦ 1 / d a b
  have h_det : (T₁.prodMap T₂).det = 2 ^ card n := by
    have h_entry (a b : n) : 2 / d a b * (1 / d a b) = if a = b then 2 else 1 := by
      by_cases hab : a = b <;> simp [d, hab, field]
    simp only [LinearMap.det_prodMap, hT₁_det, hT₂_det, ← Finset.prod_mul_distrib, h_entry]
    simp
  have h_ne : (T₁.prodMap T₂).det ≠ 0 := h_det.trans_ne (by positivity)
  have h_iso : MeasurePreserving (((T₁.prodMap T₂).equivOfDetNeZero h_ne).trans skewAddHerm) := by
    refine HasGaussianIntegral.measurePreserving _ fun p ↦ ?_
    let Z : Matrix n n ℂ := skewAddHerm (T₁ p.1, T₂ p.2)
    have h_sq (a b : n) : ‖Z a b‖ ^ 2 + ‖Z b a‖ ^ 2 =
        p.1 a b ^ 2 + p.2 a b ^ 2 + (p.1 b a ^ 2 + p.2 b a ^ 2) := by
      rw [norm_sq_skewAddHerm_of_scale (hT₁ p.1) (hT₂ p.2),
        norm_sq_skewAddHerm_of_scale (hT₁ p.1) (hT₂ p.2)]
      ring
    -- Sum over all `a`, `b`: each entry is counted twice on both sides.
    have h_sum : ∑ a : n, ∑ b : n, (‖Z a b‖ ^ 2 + ‖Z b a‖ ^ 2) =
        ∑ a : n, ∑ b : n, (p.1 a b ^ 2 + p.2 a b ^ 2 + (p.1 b a ^ 2 + p.2 b a ^ 2)) := by
      simp only [h_sq]
    change ∑ a : n, ∑ b : n, ‖Z a b‖ ^ 2 =
      ∑ a : n, ∑ b : n, p.1 a b ^ 2 + ∑ a : n, ∑ b : n, p.2 a b ^ 2
    simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a b ↦ ‖Z b a‖ ^ 2),
      Finset.sum_comm (f := fun a b ↦ p.1 b a ^ 2),
      Finset.sum_comm (f := fun a b ↦ p.2 b a ^ 2)] at h_sum
    linarith
  have hK' : Measurable fun p : Matrix n n ℝ × Matrix n n ℝ ↦ K (skewAddHerm p) :=
    hK.comp skewAddHerm.toLinearMap.continuous_of_finiteDimensional.measurable
  have h_subst : ∫⁻ Z : Matrix n n ℂ, K Z = ∫⁻ p, K (skewAddHerm (T₁.prodMap T₂ p)) :=
    (h_iso.lintegral_comp hK).symm
  simp [h_subst, lintegral_eq_abs_det_mul_comp volume h_ne hK', h_det, ENNReal.ofReal_pow,
    ← mul_assoc, ENNReal.inv_mul_cancel]

/-! ### Blocks -/

/-- A hermitian matrix of size `n₁ + n₂` is given by its two diagonal blocks, which are hermitian,
and by one block off the diagonal. In the real coordinates `t`, for which the matrix itself is
`hermOfReal t`, this change of variables preserves volume. -/
theorem exists_measurePreserving_hermBlocks [Fintype n₁] [Fintype n₂] [DecidableEq n₁]
    [DecidableEq n₂] (e : n₁ ⊕ n₂ ≃ n) :
    ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ,
      MeasurePreserving φ ∧
      ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
        t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  -- The map is a linear isometry between Euclidean spaces of the same dimension.
  let f : Matrix n n ℝ →ₗ[ℝ] Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ :=
    { toFun t := (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
        t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
      map_add' := by simp [hermOfReal, submatrix_add]
      map_smul' := by simp [hermOfReal, submatrix_smul, submatrix_neg, smul_comm I] }
  have h_entry (t : Matrix n n ℝ) (a : n₁) (b : n₂) :
      ‖hermOfReal t (e (.inl a)) (e (.inr b))‖ ^ 2 =
        t (e (.inl a)) (e (.inr b)) ^ 2 + t (e (.inr b)) (e (.inl a)) ^ 2 := by
    simp [hermOfReal, skewOfReal, div_pow, RCLike.norm_sq_eq_def]
    ring
  have h_norm (t : Matrix n n ℝ) :
      ∑ a : n₁, ∑ b : n₁, t (e (.inl a)) (e (.inl b)) ^ 2 +
        (∑ a : n₁, ∑ b : n₂, ‖hermOfReal t (e (.inl a)) (e (.inr b))‖ ^ 2 +
          ∑ a : n₂, ∑ b : n₂, t (e (.inr a)) (e (.inr b)) ^ 2) =
        ∑ a : n, ∑ b : n, t a b ^ 2 := by
    simp only [h_entry, ← e.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset n₂)) (t := (Finset.univ : Finset n₁))]
    ring
  have h_rank : Module.finrank ℝ (Matrix n n ℝ) =
      Module.finrank ℝ (Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ) := by
    simp [Module.finrank_matrix, ← card_congr e]
    ring
  -- The instances for the triple product are found once those for its last two factors are known.
  have : IsAddHaarMeasure (volume : Measure (Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ)) :=
    prod.instIsAddHaarMeasure _ _
  have : BorelSpace (Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ) := Prod.borelSpace
  obtain ⟨φ, hφ, hφ_symm⟩ := HasGaussianIntegral.exists_measurePreserving_equiv f h_norm h_rank
  exact ⟨φ.symm.toContinuousLinearEquiv.toHomeomorph,
    hφ.symm φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv, congrFun hφ_symm⟩

end Hermitian

/-- A hermitian matrix `hermOfReal t` of size `n₁ + 1`, with the extra index placed by `e`, is given
by a hermitian block of size `n₁`, by the rest of the column at the extra index and by the real
diagonal entry there. In the real coordinates `t` this change of variables preserves volume. -/
theorem exists_measurePreserving_hermCorner [Fintype n] [Fintype n₁] [DecidableEq n]
    [DecidableEq n₁] (e : n₁ ⊕ Unit ≃ n) :
    ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × (n₁ → ℂ) × ℝ,
      MeasurePreserving φ ∧
      ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        fun a : n₁ ↦ hermOfReal t (e (.inl a)) (e (.inr ())), t (e (.inr ())) (e (.inr ()))) := by
  obtain ⟨φ, φ_vol, φ_apply⟩ := exists_measurePreserving_hermBlocks e
  refine ⟨φ.trans ((Homeomorph.refl _).prodCongr (toCorner n₁).symm), ((MeasurePreserving.id _).prod
    (measurePreserving_toCorner.symm (toCorner n₁).toMeasurableEquiv)).comp φ_vol, fun t ↦ ?_⟩
  simp [φ_apply, toCorner_symm_apply]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramPolar
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The polar formula for the Gram map on bases

Let `J` be a hermitian involution of size `r` and `G = U(J)`, with the compact dual Haar measure
`dγ` (`New.haarU`). A basis `Y` whose Gram matrix `T = Yᴴ J Y` is near `J` is `γ σ(T)`, with `γ` in
`G` and `σ` a local section of the Gram map (`New.exists_isGramSection`).

* `New.IsGramSection.lintegral_eq`: the polar formula `dY = (vol U(r) / 2 ^ r) dγ dT`, where
  `vol U(r)` is `New.volU r`. The Jacobian is computed on tangent vectors: `Yᴴ J dY` has hermitian
  part `dT / 2`, and for fixed `T` it is `σᴴ (J γ⁻¹ dγ) σ`, which is skew-hermitian. The constant
  does not depend on the signature of `J`.

Notions from other files:
* `IsHermitianInvolution J`: the complex matrix `J` is hermitian and `J * J = 1`;
* `U J`: the group of `g` with `gᴴ * J * g = J`, where `volume` is the Haar measure `New.haarU J`,
  normalized so that it has mass `1` for `J = 1`;
* `gramCoords J Y`: the real coordinates of the hermitian matrix `Yᴴ * J * Y`;
* `cayleyChart J`: the Cayley parametrization of almost all of `U J` by real matrices `y` with
  `(cayleyDenom J y).det ≠ 0`; the density of the Haar measure there is `cayleyDensity J y` divided
  by `volU r`;
* `logDerivU (cayleyChart J) y`: the linear map `v ↦ γᴴ J dγ(v)`, with `γ = cayleyChart J y`;
* `skewAddHerm`: the linear equivalence from pairs of real matrices to complex matrices; its inverse
  sends `X` to the coordinates of the hermitian matrix `X + Xᴴ` and of the skew-hermitian matrix
  `(X - Xᴴ) / 2`.

## Relation to the literature

Known result: the invariant measure `dY / dT` on tuples of vectors with a given Gram matrix. Source:
C. L. Siegel, Über die analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Filter _root_.Topology

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

theorem IsHermitianInvolution.norm_det : ‖J.det‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [← norm_pow, sq, ← det_mul, IsHermitianInvolution.mul_self, det_one, norm_one]

/-- Left multiplication by an element of the unitary group `U J` preserves Lebesgue measure on
tuples of vectors. -/
theorem measurePreserving_U_mul (g : U J) :
    MeasurePreserving fun y : Matrix ι n ℂ ↦ (g : Matrix ι ι ℂ) * y := by
  refine ⟨by fun_prop, ext_of_lintegral _ fun K hK ↦ ?_⟩
  rw [lintegral_map hK (by fun_prop), lintegral_eq_det_mul_comp_mul_mul (P := (g : Matrix ι ι ℂ))
    (Q := 1) (norm_pos_iff.1 (by simp)) (by simp) hK]
  simp [← ofReal_norm]

variable (J) in
/-- The map `σ` is a differentiable section of the Gram map over the open set `V` of real
coordinates `t` of hermitian matrices, and its values there are bases. -/
structure IsGramSection (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ) : Prop where
  /-- The set `V` is open. -/
  isOpen : IsOpen V
  /-- The map `σ` is measurable on the whole space. -/
  measurable : Measurable σ
  /-- The map `σ` is differentiable on `V`. -/
  differentiableAt {t : Matrix ι ι ℝ} : t ∈ V → DifferentiableAt ℝ σ t
  /-- For `t` in `V` the Gram matrix of `σ t` has the coordinates `t`. -/
  gramCoords_eq {t : Matrix ι ι ℝ} : t ∈ V → gramCoords J (σ t) = t
  /-- For `t` in `V` the matrix `σ t` is invertible. -/
  isUnit {t : Matrix ι ι ℝ} : t ∈ V → IsUnit (σ t)

variable (J) in
/-- There are an open set `V` of coordinates of Gram matrices, containing those of `1ᴴ * J * 1 = J`,
and a differentiable section of the Gram map over `V` through the standard basis `1`. -/
theorem exists_isGramSection :
    ∃ (V : Set (Matrix ι ι ℝ)) (σ : Matrix ι ι ℝ → Matrix ι ι ℂ),
      IsGramSection J V σ ∧
      gramCoords J (1 : Matrix ι ι ℂ) ∈ V ∧
      σ (gramCoords J (1 : Matrix ι ι ℂ)) = 1 := by
  -- On the slice `β x = 1 + J X / 2`, `X = hermOfReal x`, the Gram map has derivative the identity
  -- at `0`. The inverse function theorem inverts it near `0`.
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ,
      ∀ x : Matrix ι ι ℝ, N x = J * ((2⁻¹ : ℂ) • hermOfReal x) :=
    ⟨(LinearMap.mulLeft ℝ J ∘ₗ ((2⁻¹ : ℂ) • -I • skewOfReal)).toContinuousLinearMap, fun _ ↦ rfl⟩
  let β (x : Matrix ι ι ℝ) : Matrix ι ι ℂ := 1 + N x
  have hβ : ContDiff ℝ 1 β := contDiff_const.add N.contDiff
  have hβ_zero : β 0 = 1 := by simp [β]
  have h_smooth : ContDiffAt ℝ 1 (fun x ↦ gramCoords J (β x)) 0 :=
    ((contDiff_gramCoords J).comp hβ).contDiffAt
  have h_deriv : HasFDerivAt (fun x ↦ gramCoords J (β x))
      (ContinuousLinearEquiv.refl ℝ (Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) 0 := by
    obtain ⟨D, hD, hD_apply⟩ :=
      hasFDerivAt_gramCoords J (σ := β) (t := 0) (N.hasFDerivAt.const_add 1)
    refine hD.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have h_sum : (β 0)ᴴ * J * N v + (N v)ᴴ * J * β 0 = hermOfReal v := by
      have h_left : (β 0)ᴴ * J * N v = (2⁻¹ : ℂ) • hermOfReal v := by
        simp [hN, hβ_zero, ← Matrix.mul_assoc, IsHermitianInvolution.mul_self]
      have h_right : (N v)ᴴ * J * β 0 = (2⁻¹ : ℂ) • hermOfReal v := by
        simp [hN, hβ_zero, Matrix.mul_assoc _ J J, IsHermitianInvolution.mul_self,
          IsHermitianInvolution.isHermitian.eq, conjTranspose_smul]
      rw [h_left, h_right]
      module
    rw [hD_apply, h_sum, skewCoords_I_smul_hermOfReal]
    rfl
  let σ (t : Matrix ι ι ℝ) : Matrix ι ι ℂ := β (h_smooth.localInverse h_deriv one_ne_zero t)
  have hσ_smooth : ContDiffAt ℝ 1 σ (gramCoords J (β 0)) :=
    hβ.contDiffAt.comp _ (h_smooth.to_localInverse h_deriv one_ne_zero)
  have hσ_base : σ (gramCoords J (β 0)) = 1 :=
    (congrArg β (h_smooth.localInverse_apply_image h_deriv one_ne_zero)).trans hβ_zero
  have h_near : ∀ᶠ t in 𝓝 (gramCoords J (β 0)),
      DifferentiableAt ℝ σ t ∧ gramCoords J (σ t) = t ∧ IsUnit (σ t) := by
    filter_upwards [hσ_smooth.eventually (by simp),
      (h_smooth.hasStrictFDerivAt' h_deriv one_ne_zero).eventually_right_inverse,
      hσ_smooth.continuousAt.eventually_mem (Units.isOpen.mem_nhds (by simp [hσ_base]))]
      with t h_diff h_inv h_unit
    exact ⟨h_diff.differentiableAt one_ne_zero, h_inv, h_unit⟩
  rw [hβ_zero] at h_near hσ_base
  obtain ⟨V, hV, hV_open, h_base⟩ := eventually_nhds_iff.1 h_near
  -- Outside `V` put `σ = 1`, to make it measurable.
  classical
  choose h_diff h_gram h_unit using hV
  have h_eq : Set.EqOn (V.piecewise σ 1) σ V := V.piecewise_eqOn σ 1
  exact ⟨V, V.piecewise σ 1,
    { isOpen := hV_open
      measurable := ContinuousOn.measurable_piecewise
        (fun t ht ↦ (h_diff t ht).continuousAt.continuousWithinAt) continuousOn_const
        hV_open.measurableSet
      differentiableAt ht :=
        (h_diff _ ht).congr_of_eventuallyEq (h_eq.eventuallyEq_of_mem (hV_open.mem_nhds ht))
      gramCoords_eq ht := by rw [h_eq ht, h_gram _ ht]
      isUnit ht := by simpa only [h_eq ht] using h_unit _ ht },
    h_base, (h_eq h_base).trans hσ_base⟩

namespace IsGramSection

variable {V S : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ → Matrix ι ι ℂ}

omit [IsHermitianInvolution J] in
/-- The identity `gramCoords J (σ t) = t` of a section, differentiated at `t ∈ V` in the
direction `v`. -/
theorem skewCoords_fderiv_gram (hσ : IsGramSection J V σ) {t : Matrix ι ι ℝ} (ht : t ∈ V)
    (v : Matrix ι ι ℝ) :
    skewCoords (I • ((σ t)ᴴ * J * fderiv ℝ σ t v + (fderiv ℝ σ t v)ᴴ * J * σ t)) = v := by
  obtain ⟨T, hT, hT_apply⟩ := hasFDerivAt_gramCoords J (hσ.differentiableAt ht).hasFDerivAt
  have hT_id : T = .id ℝ (Matrix ι ι ℝ) :=
    hT.unique ((hasFDerivAt_id t).congr_of_eventuallyEq
      (eventually_of_mem (hσ.isOpen.mem_nhds ht) fun _ ↦ hσ.gramCoords_eq))
  rw [← hT_apply, hT_id, ContinuousLinearMap.id_apply]

omit [IsHermitianInvolution J] in
/-- A section of the Gram map over `V` restricts to a section over each open subset of `V`. -/
theorem mono (hσ : IsGramSection J V σ) (hS : IsOpen S) (hSV : S ⊆ V) : IsGramSection J S σ :=
  ⟨hS, hσ.measurable, fun ht ↦ hσ.differentiableAt (hSV ht), fun ht ↦ hσ.gramCoords_eq (hSV ht),
    fun ht ↦ hσ.isUnit (hSV ht)⟩

omit [IsHermitianInvolution J] in
/-- Multiplying the values of a linear map `D` on the left by `P` multiplies its Jacobian, read in
the coordinates `skewAddHerm.symm`, by `‖det P‖ ^ (2 r)`, where `r` is the size of the matrices. -/
theorem abs_det_skewAddHerm_mulLeft_comp (P : Matrix ι ι ℂ)
    (D : Matrix ι ι ℝ × Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℂ) :
    |(skewAddHerm.symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P ∘ₗ D).det| =
      ‖P.det‖ ^ (2 * card ι) * |(skewAddHerm.symm.toLinearMap ∘ₗ D).det| := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := mulRightLinearMap ι ℝ 1 ∘ₗ mulLeftLinearMap ι ℝ P
  have h_factor : skewAddHerm.symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P ∘ₗ D =
      (skewAddHerm.symm.toLinearMap ∘ₗ L ∘ₗ skewAddHerm.toLinearMap) *
        (skewAddHerm.symm.toLinearMap ∘ₗ D) :=
    LinearMap.ext fun p ↦ by simp [L]
  have h_conj : (skewAddHerm.symm.toLinearMap ∘ₗ L ∘ₗ skewAddHerm.toLinearMap).det = L.det :=
    LinearMap.det_conj L skewAddHerm.symm
  rw [h_factor, map_mul, h_conj, det_mulLeft_mulRight_real]
  simp

/-- Let `J` be a hermitian involution, and let `σ` be a differentiable section over the open set `V`
of the Gram map `gramCoords J` (the real coordinates of `Yᴴ J Y`), whose values `σ t` are
invertible. Then every complex matrix `Y` with `t = gramCoords J Y` in `V` is `γ σ(t)` for some `γ`
in `U(J)`. -/
theorem exists_mul_eq (hσ : IsGramSection J V σ) {Y : Matrix ι ι ℂ} (hY : gramCoords J Y ∈ V) :
    ∃ γ : U J, (γ : Matrix ι ι ℂ) * σ (gramCoords J Y) = Y := by
  set Z : Matrix ι ι ℂ := σ (gramCoords J Y)
  have h_unit : IsUnit Z.det := (isUnit_iff_isUnit_det Z).1 (hσ.isUnit hY)
  have h_gram : Yᴴ * J * Y = Zᴴ * J * Z := by
    simp only [← hermOfReal_gramCoords IsHermitianInvolution.isHermitian, Z, hσ.gramCoords_eq hY]
  have h_mem : (Y * Z⁻¹)ᴴ * J * (Y * Z⁻¹) = J :=
    calc (Y * Z⁻¹)ᴴ * J * (Y * Z⁻¹) = Z⁻¹ᴴ * (Yᴴ * J * Y) * Z⁻¹ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Z * Z⁻¹)ᴴ * J * (Z * Z⁻¹) := by simp only [h_gram, conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by simp [mul_nonsing_inv Z h_unit]
  exact ⟨U.of IsHermitianInvolution.isUnit _ h_mem, nonsing_inv_mul_cancel_right Z Y h_unit⟩

end IsGramSection

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.HolomorphicIntegrals
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound

In the strong integral, operator-valued functions are integrated vector by vector, so no
measurability in the operator norm is needed. In the results on analytic families, E is a
finite-dimensional complex normed space, K a compact R₁ space and f : E → K → ℂ a family of
functions on K with parameter in E. The file also contains the Schwarz lemma in normed spaces,
holomorphy of dominated parameter integrals, a uniqueness result for analytic functions along
submersions, and Euler's beta integral together with Hua's bound for negative powers of
determinants.

## Main definitions and results

* `New.strongIntegral`: the operator `x ↦ ∫ y, F y x ∂μ`, when this map is a bounded operator.
* `New.DiscreteSeries.IsAnalyticFamily`: the map x ↦ f(x, ·) into the Banach space C(K, ℂ) is
  analytic at a point.
* `New.DiscreteSeries.IsAnalyticFamily.analyticAt_integral`: then x ↦ ∫ f(x, k) dμ(k) is analytic,
  for a finite Borel measure μ.
* `New.analyticAt_of_eventually_differentiableAt`: a map between finite-dimensional complex spaces
  that is differentiable near p is analytic at p.
* `New.eventually_differentiableAt_integral`: an integral of holomorphic functions of a parameter in
  a finite-dimensional space, dominated by an integrable function, is holomorphic.
* `New.hua_integral_le`: Hua's bound for the integral of a negative power of `|det (M + Yᴴ Y)|`,
  where `Y = X S + A`, over the rows of `X`, one row at a time;
  `New.lintegral_norm_det_add_inv_pow_le` is a cruder form for `Y = S X + c` and at least seven
  columns.

## Relation to the literature

Known result: an upper bound for Hua's determinant integral. The integral is bounded only from
above, with an affine change of the rows, instead of being computed exactly. Source: Hua, Harmonic
Analysis of Functions of Several Complex Variables in the Classical Domains, AMS 1963.
-/

/-! ## The strong integral of a family of bounded operators -/

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

The idea is Cauchy's formula in one coordinate at a time, the circle being adjoined to K.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.AbstractMeasure

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {p : E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]
  {f : E → K → ℂ}

/-- Let E be a finite-dimensional complex normed space and F a complex normed space. If ι : K → F is
continuous, K is compact and R₁, and Θ is analytic at (p, ι k) for every k, then x ↦ Θ(x, ι ·) is
analytic at p ∈ E as a map to C(K, ℂ), that is, an `IsAnalyticFamily` at p. -/
lemma DiscreteSeries.IsAnalyticFamily.of_analyticAt [R1Space K] {ι : K → F} (hι : Continuous ι)
    (Θ : E × F → ℂ) (hΘ : ∀ k : K, AnalyticAt ℂ Θ (p, ι k)) :
    IsAnalyticFamily (fun (x : E) (k : K) ↦ Θ (x, ι k)) p := by
  -- By compactness of `K`, `Θ` is analytic at `(x, ι k)` for all `k` and all `x` near `p`.
  have h_near : ∀ᶠ x : E in nhds p, ∀ k : K, AnalyticAt ℂ Θ (x, ι k) := by
    simpa using isCompact_univ.eventually_forall_mem (fun x k ↦ (x, ι k))
      {y | AnalyticAt ℂ Θ y} fun k _ ↦ (hΘ k).eventually_analyticAt
  refine isAnalyticFamily_of_continuousAt_of_differentiableAt ?_
    (h_near.mono fun x hx k ↦ (hx k).differentiableAt.comp x (by fun_prop))
  filter_upwards [h_near] with x hx k
  have h_an : AnalyticAt ℂ Θ (x, ι k) := hx k
  fun_prop

end New

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

/-!
## Submodules as complex normed spaces

A submodule of a complex normed space is a normed space over ℂ, for the seminormed group structure
that comes from its normed group structure.
-/

/-! ## Analytic functions vanishing on the image of a submersion -/

/-!
## Euler's beta integral and Hua's integral bound

The integrals are lower Lebesgue integrals with values in `[0, ∞]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.HeisenbergModel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg cocycles, vacua, the reproducing model and Schur's lemma

This file sets up an abstract setting for the Weil representation that covers the real places
and the adeles. The data are a topological abelian group `W` with a measure `μ`, a Heisenberg
cocycle `β` on `W`, and a vacuum `e` for it. It also defines multiplier actions of a group `G` on
`W`. The vacuum defines a space of integrable functions reproduced by a kernel, on which `W` acts
by a Heisenberg representation `ρ`. The file proves superposition and Schur's lemma for this model.

## Main definitions and results

* `New.Heisenberg W`: a continuous alternating bicharacter `β`, the cocycle of a Heisenberg group.
* `New.Heisenberg.IsVacuum`: a function `e` on `W` that plays the part of the matrix coefficient of
  a vacuum vector (a Gaussian, or a lattice indicator times a semicharacter).
* `New.Heisenberg.MultiplierAction`: a group `G` acting on `W` by symmetries, with a multiplier `Δ`
  that turns a double integral of `e` and `β` attached to the action into a given `c` (by default
  `1`).
* `New.Heisenberg.IsVacuum.Model`: integrable v with v x = ∫ v y β(y, x) e(x - y), a Banach space
  for the L¹ norm, with the representation `New.Heisenberg.IsVacuum.heisenbergRep`, the vector
  `New.Heisenberg.IsVacuum.vacElem` and the form `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.IsVacuum.form_eq_mul_modelInner`,
  `New.Heisenberg.IsVacuum.eq_smul_one_of_commute`: Schur's lemma. An invariant form is a multiple
  of the inner product, and a bounded operator that commutes with the representation is a scalar.
  `New.Heisenberg.IsVacuum.integral_form_eq_mul_modelInner` treats a form given as an integral.

## Relation to the literature

Known; see `Lib.Weil.Construction.WeilOperators` for sources.
-/

noncomputable section

/-!
## Heisenberg cocycles, representations, vacua and multiplier actions

* `New.Heisenberg.Rep`: isometric operators `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)`.
-/

/-!
## First properties of cocycles, representations and vacua

* `New.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `New.Heisenberg.IsVacuum.norm_le_one`: a vacuum
  has `L²` norm one and is bounded by one.
-/

section HeisenbergBasic

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex

namespace New.Heisenberg

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

/-!
## The L¹ reproducing model of a vacuum and Schur's lemma

* `New.Heisenberg.Rep.integrated`: the integrated action ∫ v y • R.ρ y f on any representation R.
* `New.Heisenberg.IsVacuum.map_eq_integral`, `New.Heisenberg.IsVacuum.hom_ext` (superposition):
  every v is the integral of the translates of the vacuum against v, so these translates determine
  bounded maps.
* `New.Heisenberg.IsVacuum.integrated_eq_smul`: in the model itself, the integrated action of v on
  w is w(0) • v.
-/

section Model

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Subtype _root_.LinearMap _root_.DFunLike

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The space and its norm -/

variable [μ.IsAddHaarMeasure]

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

attribute [local simp] _root_.GRHReadable.New.Heisenberg.IsVacuum.norm_apply_le
omit [μ.IsAddHaarMeasure] in
/-- The function ‖v(·)‖² is integrable for v in the model: v is integrable and bounded by its
norm. -/
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ := by
  have h_bound (y : W) : ‖‖v y‖ ^ 2‖ ≤ ‖‖v‖ • v y‖ := by
    simpa [sq, norm_smul] using mul_le_mul_of_nonneg_right (norm_apply_le y v) (norm_nonneg (v y))
  exact (v.integrable.smul ‖v‖).mono (by fun_prop) (.of_forall h_bound)

end IsVacuum

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-! ### The integrated action -/

namespace IsVacuum

/-! ### Bounded maps and invariant forms on the model -/

/-- A bounded continuous K from W to a Banach space X yields a bounded linear map L from the model
to X (in the proof, L v = ∫ v y • K y) that behaves as if it sent the translate
`heisenbergOp y vacElem` of the vacuum to K y: if bounded maps M, N into the Banach space Y satisfy
M (K y) = N (heisenbergOp y vacElem) for all y, then M ∘ L = N. -/
lemma exists_lift {K : W → X} (hK : Continuous K) {C : ℝ} (hC : ∀ y : W, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ (M : X →L[ℂ] Y) (N : Model H →L[ℂ] Y),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ v : Model H, M (L v) = N v := by
  -- `L v = ∫ v y • K y`; the integrand is integrable because `v` is and `K` is bounded.
  have h_int (v : Model H) : Integrable (fun y ↦ (valueAt y).smulRight (K y) v) μ :=
    v.integrable.smul_bdd C (by fun_prop) (.of_forall hC)
  refine ⟨strongIntegral μ fun y ↦ (valueAt y).smulRight (K y), fun M N hMN v ↦ ?_⟩
  -- `M` passes under the integral, and `N v = ∫ v y • N (heisenbergOp y vacElem)`.
  have h_point (y : W) : M ((valueAt y).smulRight (K y) v) = v y • N (heisenbergOp y vacElem) := by
    rw [ContinuousLinearMap.smulRight_apply, valueAt_apply, map_smul, hMN y]
  rw [strongIntegral_apply _ _ h_int, ← M.integral_comp_comm (h_int v), map_eq_integral]
  exact integral_congr_ae (.of_forall h_point)

/-- Uniqueness of the invariant form, a form of Schur's lemma for the Heisenberg representation. Let
W be a locally compact, second countable abelian group with Haar measure μ, and let e be a vacuum
for the bicharacter β of `H` and μ. Let `Model H` be the space of integrable v with v(x) = ∫ v(y)
β(y,x) e(x−y) dμ(y), and let ρ(x) = `heisenbergOp x` send v to z ↦ β(x,z) v(z−x). If B_z (z ∈ Z) are
bounded sesquilinear forms on `Model H`, each z ↦ B_z(v,w) is ν-integrable, and ∫B_z dν is invariant
under all ρ(x), then ∫B_z(v,w) dν = (∫B_z(e,e) dν)·⟨v,w⟩, where ⟨v,w⟩ = ∫ conj(v) w dμ. -/
lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z : Type*} {m : MeasurableSpace Z}
    {ν : Measure Z} (B : Z → Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_int : ∀ v w : Model H, Integrable (fun z : Z ↦ B z v w) ν)
    (hB_inv : ∀ (x : W) (f g : Model H),
      ∫ z : Z, B z (heisenbergOp x f) (heisenbergOp x g) ∂ν = ∫ z : Z, B z f g ∂ν)
    (v w : Model H) :
    ∫ z : Z, B z v w ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * modelInner v w := by
  -- Write `B(f, u) = ∫ B z f u ∂ν`. Expanding the vacuum into its translates and using invariance
  -- and `integrated_eq_smul` gives `B(f, vacElem) = B(vacElem, vacElem) * conj (f 0)`. Translating
  -- this gives the claim for `w = heisenbergOp y vacElem`, which suffices by `hom_ext`.
  have h_right (f u : Model H) : strongIntegral ν (B · f) u = ∫ z : Z, B z f u ∂ν :=
    strongIntegral_apply _ _ (hB_int f) u
  -- By invariance a translation moves from the second argument to the first.
  have h_move (x : W) (f u : Model H) :
      ∫ z : Z, B z f (heisenbergOp x u) ∂ν = ∫ z : Z, B z (heisenbergOp (-x) f) u ∂ν := by
    simpa [Rep.mul, self_eq_one] using hB_inv x (heisenbergOp (-x) f) u
  obtain ⟨T, hT⟩ :
      ∃ T : Model H →L[ℂ] ℂ, ∀ f : Model H, T f = conj (∫ z : Z, B z f vacElem ∂ν) := by
    refine ⟨strongIntegral ν fun z ↦ innerSLFlip ℂ 1 ∘SL (B z).flip vacElem, fun f ↦ ?_⟩
    rw [strongIntegral_apply _ _ fun f ↦ (hB_int f vacElem).inner_const _]
    simp [← integral_conj]
  have h_vac (f : Model H) :
      ∫ z : Z, B z f vacElem ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * conj (f 0) := by
    apply (starRingEnd ℂ).injective
    calc conj (∫ z : Z, B z f vacElem ∂ν)
      _ = conj (∫ y : W, e y * ∫ z : Z, B z (heisenbergOp y f) vacElem ∂ν ∂μ) := by
        rw [← h_right, map_eq_integral, ← integral_neg_eq_self]
        simp [h_right, h_move, he.apply_neg]
      _ = T (he.heisenbergRep.integrated vacElem f) := by
        rw [Rep.map_integrated_eq_integral, ← integral_conj]
        simp [hT, he.conj_apply]
      _ = conj ((∫ z : Z, B z vacElem vacElem ∂ν) * conj (f 0)) := by
        simp [hT, mul_comm, integral_const_mul]
  have h_form :
      strongIntegral ν (B · v) = (∫ z : Z, B z vacElem vacElem ∂ν) • modelInner v := by
    refine hom_ext fun y ↦ ?_
    rw [h_right, h_move, h_vac]
    simp [← conj_modelInner (heisenbergOp y vacElem)]
  rw [← h_right v w, h_form, _root_.smul_apply, smul_eq_mul]

end IsVacuum

end New.Heisenberg

end Model

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.MultiplierAction end GRHReadable.New.Heisenberg.MultiplierAction
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_mul`, `New.Heisenberg.IsVacuum.modelInner_weilOp`: if c(g, 1) = 1,
  the Weil operators `New.Heisenberg.IsVacuum.weilOp` multiply up to the cocycle c and preserve the
  inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).

Notions from other files:
* `New.Heisenberg.IsVacuum.Model`: the integrable functions v with v x = ∫ v y β(y, x) e(x - y),
  with the L¹ norm and the inner product `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.MultiplierAction`: an action of `G` on `W` preserving `β` and `μ`, with a
  multiplier `Δ` and a cocycle `c`.
* `New.Heisenberg.IsVacuum.heisenbergOp`, `New.Heisenberg.IsVacuum.vacElem`: the Heisenberg
  operators ρ(x) on the model and the vacuum `e` as an element of the model.

## Relation to the literature

This file contributes to the adelic Weil representation of a unitary group and the invariant theta
functional. See `Lib.Weil.MixedModel.ZeroTerm`. Sources: Weil; Kudla.

The usual proof of the product rule ω(g) ω(h) = ω(gh) compares ω with a Schrödinger model on a
Siegel parabolic subgroup of a split space, and then uses the Iwasawa decomposition and the sum
V ⊕ V⁻. The proof here does not use a Schrödinger model. The scalar c(g, h) in
ω(g) ω(h) = c(g, h) ω(gh) is an integral of three vacua times values of the multiplier
(`New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`). Later files show directly that it is
1, from three local facts: a Gaussian determinant at the real places (`New.Fock.realAction`),
positivity at the split places and the sign of a Gauss sum at the inert places
(`New.stdLattice.mem_cocycleRadical`). The formulas of the Schrödinger model are then proved for the
slices in `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## Weil operators: cocycle relation, unitarity and continuity

Below, `B` is an action of `G` on `W` with multiplier `Δ` and cocycle `c`
(`New.Heisenberg.MultiplierAction`), `A` one with cocycle `1`, `ρ = heisenbergOp` and
`vac = vacElem`.

* `New.Heisenberg.IsVacuum.weilOp`: the operator v ↦ Δ(g) ∫ v(y) ρ(gy) vac dμ(y).
* `New.Heisenberg.IsVacuum.integrated_moveBy_vacElem_eq_smul`: a nonzero overlap with the vacuum
  determines a unitary intertwining operator.
* `New.Heisenberg.IsVacuum.cocycleRadical`: the elements s with c(g, s) = 1 for all g, a subgroup.
-/

namespace New.Heisenberg.IsVacuum

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-- Let `B` be a multiplier action of `G` on the vacuum datum (`H`, `μ`, `e`), let `g : G`, and on
the model space of `e` let ρ(y) = `heisenbergOp y` and vac = `vacElem`. If `T` is a bounded
surjective operator on the model that preserves `modelInner` and satisfies T ρ(y) = ρ(g • y) T, then
for every model vector `v`, ∫ v(y) ρ(g • y) vac dμ(y) = conj((T vac)(0)) · T v. So the overlap ⟨vac,
T vac⟩ = (T vac)(0) determines `T` when it is not zero. -/
lemma integrated_moveBy_vacElem_eq_smul (T : Model H →L[ℂ] Model H)
    (hT_surj : Function.Surjective T)
    (hT_inner : ∀ v w : Model H, modelInner (T v) (T w) = modelInner v w)
    (hT_heis : ∀ (y : W) (w : Model H), T (heisenbergOp y w) = heisenbergOp (g • y) (T w)) :
    (heisenbergRep.moveBy B g).integrated v vacElem = starRingEnd ℂ (T vacElem 0) • T v := by
  -- Apply `T` to `integrated_eq_smul` for the vector `u` with `T u = vac`.
  obtain ⟨u, hu⟩ : ∃ u : Model H, T u = vacElem := hT_surj vacElem
  have h_overlap : u 0 = starRingEnd ℂ (T vacElem 0) := by
    calc u 0 = modelInner vacElem u := (modelInner_vacElem u).symm
      _ = modelInner (T vacElem) vacElem := by rw [← hT_inner, hu]
      _ = starRingEnd ℂ (T vacElem 0) := by rw [← conj_modelInner, modelInner_vacElem]
  calc (heisenbergRep.moveBy B g).integrated v vacElem
      = (heisenbergRep.moveBy B g).integrated v (T u) := by rw [hu]
    _ = T (heisenbergRep.integrated v u) := (map_integrated heisenbergRep T v u hT_heis).symm
    _ = starRingEnd ℂ (T vacElem 0) • T v := by rw [integrated_eq_smul, map_smul, h_overlap]

/-! ### The Weil representation -/

attribute [local semireducible] _root_.GRHReadable.New.Heisenberg.IsVacuum.weilRep in
/-- The value at `x` of the Weil operator of `g` on `v` is Δ(g) ∫ v(y) β(g • y, x) e(x − g • y)
dμ(y). -/
lemma weilRep_apply_eq_integral :
    weilRep A g v x = A.Δ g * ∫ y : W, v y * (H.β (g • y) x * e (x - g • y)) ∂μ := by
  simp [weilRep, integrated_apply_eq_integral]

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound

* `New.Heisenberg.IsVacuum.wiener_bound`: a sum of coefficients along a group homomorphism into `W₁`
  is bounded by the number of terms that fall in a fixed compact set, times a constant `M` and the
  norm of the model vector `v`.
* `New.Heisenberg.OrthogonalSum.tmul`: the tensor product of model vectors, a product of functions.
  It is multiplicative for norms and inner products (`New.Heisenberg.OrthogonalSum.norm_tmul`,
  `New.Heisenberg.OrthogonalSum.modelInner_tmul`).
* `New.Heisenberg.OrthogonalSum.weilRep_tmul`, `New.Heisenberg.Rep.integrated_tmul`: the tensor
  product is compatible with the Weil representation and with the integrated action.
-/

namespace New.Heisenberg

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Set _root_.GRHReadable.New.Heisenberg.MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

/-! ### Wiener's bound -/

/-- Wiener's bound. Let `T` be a bounded map from the model space of the vacuum `e` to a space `X`,
and let `W` act on the model space by `ρ = heisenbergOp`. Assume that a vector `u` has `u 0 ≠ 0`,
that `W₁` is Hausdorff, that `κ : W₁ → W` is a continuous homomorphism, and that
`‖T ρ(z + κ x) u‖ = ‖g (t z + x)‖` for all `z` in `W` and `x` in `W₁`, with an integrable `g` on
`W₁` and some function `t : W → W₁`. Then there are a compact set `B` in `W₁` and a constant `M`
with the following property. For every additive group `I`, every homomorphism `φ : I → W₁` and
every `v`, the sum over `i` of `‖T ρ(κ (φ i)) v‖` is at most `M ‖v‖` times the number of `i` with
`φ i ∈ B`. -/
lemma IsVacuum.wiener_bound [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (hu : u 0 ≠ 0)
    (κ : W₁ →ₜ+ W) {g : W₁ → X} (hg : Integrable g μ₁) (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (x : W₁), ‖T (heisenbergOp (z + κ x) u)‖ₑ = ‖g (t z + x)‖ₑ) :
    ∃ B : Set W₁,
      IsCompact B ∧
      ∃ M : NNReal, ∀ {I : Type*} [AddGroup I] (φ : I →+ W₁) (v : Model H),
        ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  -- Put `G s = ∫ ‖v z‖ ‖T heisenbergOp(z + κ s) u‖ dz`, so that `∫ G = ‖g‖ ‖v‖`. The value at `x`
  -- is bounded by a multiple of the integral of `G` over `x + K`, `K` a compact neighbourhood of
  -- `0`, and a point lies in at most `#φ⁻¹(B)` of the translates `φ i + K`, where `B = -K + K`.
  obtain ⟨K, hK, hK₀⟩ : ∃ K : Set W₁, IsCompact K ∧ K ∈ nhds 0 := exists_compact_mem_nhds 0
  obtain ⟨B, hB, mem_B⟩ : ∃ B : Set W₁, IsCompact B ∧ ∀ a ∈ K, ∀ b ∈ K, -a + b ∈ B :=
    ⟨_, hK.neg.add hK, fun a ha b hb ↦ add_mem_add (neg_mem_neg.mpr ha) hb⟩
  have u_cont : Continuous fun s : W₁ ↦ ‖u (-κ s)‖ₑ :=
    (continuous u).enorm.comp (map_continuous κ).neg
  -- `u (-κ s) ≠ 0` for `s` near `0`, so the integral of its norm over `K` is positive.
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 < r * ∫⁻ s in K, ‖u (-κ s)‖ₑ ∂μ₁ := by
    refine exists_nat_mul_gt ((setLIntegral_pos_iff u_cont.measurable).mpr ?_).ne' one_ne_top
    have hu_zero : ‖u (-κ 0)‖ₑ ≠ 0 := by simpa using hu
    exact μ₁.measure_pos_of_mem_nhds ((u_cont.continuousAt.eventually_ne hu_zero).and hK₀)
  obtain ⟨M, hM⟩ : ∃ M : NNReal, ∫⁻ x : W₁, ‖g x‖ₑ ∂μ₁ = M :=
    ⟨_, (coe_toNNReal hg.hasFiniteIntegral.ne).symm⟩
  -- The constant is nonzero, so that the bound is trivial when `φ ⁻¹' B` is infinite.
  refine ⟨B, hB, r * M + 1, fun {I} _ φ v ↦ ?_⟩
  obtain hN | ⟨N, hN⟩ : (φ ⁻¹' B).encard = ⊤ ∨ ∃ N : ℕ, (φ ⁻¹' B).encard = N := by
    cases (φ ⁻¹' B).encard <;> simp
  · by_cases hv : v = 0 <;> simp [hN, hv]
  -- If `y` lies in the translates of `K` by `φ i` and `φ i₀`, then `φ (i - i₀)` lies in `B`.
  have h_encard_le (y : W₁) : {i : I | y ∈ (· - φ i) ⁻¹' K}.encard ≤ N := by
    obtain h_empty | ⟨i₀, hi₀⟩ := {i : I | y ∈ (· - φ i) ⁻¹' K}.eq_empty_or_nonempty
    · rw [h_empty, encard_empty]
      exact zero_le
    · have h_mem (i : I) (hi : y - φ i ∈ K) : φ (i - i₀) ∈ B := by
        simpa using mem_B (y - φ i) hi (y - φ i₀) hi₀
      rw [← hN]
      exact encard_le_encard_of_injOn (f := (· - i₀)) h_mem sub_left_injective.injOn
  let G (s : W₁) : ℝ≥0∞ := ∫⁻ z : W, ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ
  have G_int : ∫⁻ s : W₁, G s ∂μ₁ = M * ‖v‖ₑ := by
    -- The norm of a model vector is its `L¹` norm.
    have h_norm_toL1 : ‖Integrable.toL1 (v : W → ℂ) v.integrable‖ₑ = ‖v‖ₑ := rfl
    -- For fixed `z` the integral over `s` is that of a translate of `g`.
    have h_inner (z : W) :
        ∫⁻ s : W₁, ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ₁ = M * ‖v z‖ₑ := by
      simp_rw [h_enorm_eq]
      rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_add_left_eq_self (‖g ·‖ₑ), hM, mul_comm]
    calc ∫⁻ s : W₁, G s ∂μ₁
      _ = ∫⁻ z : W, ∫⁻ s : W₁, ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ₁ ∂μ :=
        (lintegral_lintegral_swap (by fun_prop)).symm
      _ = M * ∫⁻ z : W, ‖v z‖ₑ ∂μ := by
        simp_rw [h_inner]
        exact lintegral_const_mul' _ _ coe_ne_top
      _ = M * ‖v‖ₑ := by rw [← h_norm_toL1, Integrable.enorm_toL1]
  -- By `integrated_eq_smul`, `∫ v z • heisenbergOp(z) heisenbergOp(κ s) u dz` is `v` times the
  -- value of `heisenbergOp(κ s) u` at `0`, which has norm `‖u (-κ s)‖`; apply
  -- `T ∘ heisenbergOp(κ x)`.
  have G_ge (x s : W₁) : ‖u (-κ s)‖ₑ * ‖T (heisenbergOp (κ x) v)‖ₑ ≤ G (x + s) := by
    have h_bound :
        ‖(T ∘L heisenbergOp (κ x)) (heisenbergRep.integrated v (heisenbergOp (κ s) u))‖ₑ ≤
          ∫⁻ z : W,
            ‖v z • (T ∘L heisenbergOp (κ x)) (heisenbergOp z (heisenbergOp (κ s) u))‖ₑ ∂μ := by
      rw [heisenbergRep.map_integrated_eq_integral (T ∘L heisenbergOp (κ x))]
      exact enorm_integral_le_lintegral_enorm _
    simpa [G, norm_smul, ← ofReal_norm, add_left_comm, mul, norm_eq_one] using h_bound
  -- Multiply `G_ge` by `r`, integrate over `s ∈ K` and use `hr`.
  have h_enorm_le_setLIntegral (i : I) :
      ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ r * ∫⁻ s in (· - φ i) ⁻¹' K, G s ∂μ₁ := by
    grw [← (measurePreserving_add_left μ₁ (φ i)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft (φ i)), ← one_mul ‖T (heisenbergOp (κ (φ i)) v)‖ₑ, hr, mul_assoc,
      lintegral_mul_const_le]
    gcongr
    · simp [preimage]
    · exact G_ge (φ i) _
  calc ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ
    _ ≤ ∑' i : I, r * ∫⁻ s in (· - φ i) ⁻¹' K, G s ∂μ₁ :=
        ENNReal.tsum_le_tsum h_enorm_le_setLIntegral
    _ = r * ∫⁻ s : W₁, G s ∂.sum fun i : I ↦ μ₁.restrict ((· - φ i) ⁻¹' K) := by
      rw [lintegral_sum_measure, ENNReal.tsum_mul_left]
    _ ≤ r * ∫⁻ s : W₁, G s ∂N • μ₁ := by
      grw [sum_restrict_le (fun i ↦ measurable_sub_const (φ i) hK.measurableSet) h_encard_le,
        μ₁.restrict_le_self]
    _ = N * (r * M) * ‖v‖ₑ := by simp [G_int, mul_assoc, mul_left_comm]
    _ ≤ (φ ⁻¹' B).encard * (r * M + 1 : NNReal) * ‖v‖ₑ := by
      simp [hN, mul_le_mul_left, mul_le_mul_right]

/-! ### Tensor products along a splitting -/

attribute [local simp] _root_.GRHReadable.New.Heisenberg.Rep.left
attribute [local simp] _root_.GRHReadable.New.Heisenberg.Rep.right
attribute [local simp] _root_.GRHReadable.New.Heisenberg.OrthogonalSum.tmul_apply
/-- The product rule for the Weil representation of an orthogonal sum. Identify `W` with
`W₁ × W₂` by `S.equiv`, and let `A`, `A₁`, `A₂` be actions with cocycle 1 of groups `G`, `G₁`,
`G₂` on `W`, `W₁`, `W₂`. If `g` acts as `(g₁, g₂)` and its multiplier is the product of theirs,
then the Weil operator of `g` is the tensor product of those of `g₁` and `g₂`. -/
lemma OrthogonalSum.weilRep_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁]
    [DistribMulAction G₁ W₁] [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] (A : H.MultiplierAction μ e G)
    (A₁ : H₁.MultiplierAction μ₁ e₁ G₁) (A₂ : H₂.MultiplierAction μ₂ e₂ G₂) {g : G} {g₁ : G₁}
    {g₂ : G₂} (h_delta_eq : Δ A g = Δ A₁ g₁ * Δ A₂ g₂)
    (h_smul_equiv : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) (v : Model H₁)
    (w : Model H₂) :
    weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) := by
  -- Evaluate at a point `S.equiv (a, b)`: the integral over `W` that defines `weilRep` splits into
  -- the product of the two integrals over `W₁` and `W₂`.
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  let F₁ (y : W₁) : ℂ := v y * (H₁.β (g₁ • y) a * e₁ (a - g₁ • y))
  let F₂ (y : W₂) : ℂ := w y * (H₂.β (g₂ • y) b * e₂ (b - g₂ • y))
  have h_split (y : W₁ × W₂) :
      S.tmul v w (S.equiv y) *
          (H.β (g • S.equiv y) (S.equiv (a, b)) * e (S.equiv (a, b) - g • S.equiv y)) =
        F₁ y.1 * F₂ y.2 := by
    simp only [F₁, F₂, h_smul_equiv, ← map_sub, S.beta_equiv, S.vac_equiv, S.tmul_apply,
      S.equiv.symm_apply_apply, Prod.mk_sub_mk]
    ring
  calc weilRep A g (S.tmul v w) (S.equiv (a, b))
    _ = Δ A g * ∫ y : W₁ × W₂, F₁ y.1 * F₂ y.2 ∂μ₁.prod μ₂ := by
      simp_rw [weilRep_apply_eq_integral, S.integral_eq_integral_prod, h_split]
    _ = (Δ A₁ g₁ * ∫ y : W₁, F₁ y ∂μ₁) * (Δ A₂ g₂ * ∫ y : W₂, F₂ y ∂μ₂) := by
      rw [integral_prod_mul, h_delta_eq, mul_mul_mul_comm]
    _ = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) (S.equiv (a, b)) := by
      rw [S.tmul_apply, S.equiv.symm_apply_apply, weilRep_apply_eq_integral,
        weilRep_apply_eq_integral]

/-- Integrating `v ⊗ w` against `R` is integrating `w` against the restriction `R.right S` of `R` to
`W₂`, then `v` against its restriction `R.left S` to `W₁`. -/
lemma Rep.integrated_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] :
    R.integrated (S.tmul v w) f = (R.left S).integrated v ((R.right S).integrated w f) := by
  -- The left side is an integral over `W₁ × W₂`, the right side the iterated integral. Fubini's
  -- theorem applies: the integrand is the integrable `v ⊗ w` times a continuous function
  -- bounded by `‖f‖`.
  have h_integrable :
      Integrable (fun x : W₁ × W₂ ↦ (v x.1 * w x.2) • R.ρ (S.equiv x) f) (μ₁.prod μ₂) :=
    (v.integrable.mul_prod w.integrable).smul_bdd ‖f‖ (by fun_prop) (by simp [norm_map])
  have h_rho (a : W₁) (b : W₂) :
      (R.left S).ρ a ((R.right S).ρ b f) = R.ρ (S.equiv (a, b)) f := by
    simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  have h_inner (a : W₁) : ∫ b : W₂, (v a * w b) • R.ρ (S.equiv (a, b)) f ∂μ₂ =
      v a • (R.left S).ρ a ((R.right S).integrated w f) := by
    simp_rw [map_integrated_eq_integral, h_rho, ← integral_smul, smul_smul]
  calc R.integrated (S.tmul v w) f
    _ = ∫ x : W₁ × W₂, (v x.1 * w x.2) • R.ρ (S.equiv x) f ∂μ₁.prod μ₂ := by
      simp_rw [integrated_apply, S.integral_eq_integral_prod, S.tmul_apply,
        S.equiv.symm_apply_apply]
    _ = ∫ a : W₁, ∫ b : W₂, (v a * w b) • R.ρ (S.equiv (a, b)) f ∂μ₂ ∂μ₁ :=
      integral_prod _ h_integrable
    _ = (R.left S).integrated v ((R.right S).integrated w f) := by
      simp_rw [h_inner, (R.left S).integrated_apply]

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum: an isomorphism φ : W₁ × W₂ ≃ W of topological groups under which
β = β₁β₂ and e = e₁e₂. Then the tensor product `S.tmul`, which sends `v`, `w` to the function φ(x₁,
x₂) ↦ v(x₁) w(x₂) in `Model H`, takes the pair of vacua `vacElem` (e₁ and e₂) to the vacuum
`vacElem` (e). -/
lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem := by
  simp [← S.vac_equiv, IsVacuum.ext_iff]

/-- Let `S` be an orthogonal sum φ : W₁ × W₂ ≃ W, under which β = β₁β₂ and e = e₁e₂, and let
v ⊗ w = `S.tmul v w` be the model vector φ(x₁, x₂) ↦ v(x₁) w(x₂). Then ρ(x) of `v ⊗ w` is ρ₁(x₁)
v ⊗ ρ₂(x₂) w, where (x₁, x₂) = `S.equiv.symm x` and ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z)
v(z − x)). -/
lemma OrthogonalSum.heisenbergOp_tmul :
    IsVacuum.heisenbergOp x (S.tmul v w) =
      S.tmul (IsVacuum.heisenbergOp (S.equiv.symm x).1 v)
        (IsVacuum.heisenbergOp (S.equiv.symm x).2 w) := by
  simp [map_sub, mul_mul_mul_comm, ← S.beta_equiv, IsVacuum.ext_iff]

/-- A translate of the vacuum is the product of translates of the two vacua. -/
lemma OrthogonalSum.heisenbergOp_equiv_vacElem (a : W₁) (b : W₂) :
    IsVacuum.heisenbergOp (S.equiv (a, b)) vacElem =
      S.tmul (IsVacuum.heisenbergOp a vacElem) (IsVacuum.heisenbergOp b vacElem) := by
  rw [← S.tmul_vacElem, S.heisenbergOp_tmul, S.equiv.symm_apply_apply]

/-- Restriction of functions to `W₂` along `φ = S.equiv` is a bounded map `r` from the model of `e`
to the model of `e₂`, and ∫ v(y) ρ(φ(y, 0)) u dμ₁(y) = v ⊗ r u for `v` in the model of `e₁` and
`u` in the model of `e`. -/
lemma OrthogonalSum.exists_restriction :
    ∃ r : Model H →L[ℂ] Model H₂,
      (∀ (u : Model H) (b : W₂), r u b = u (S.equiv (0, b))) ∧
      ∀ (v : Model H₁) (u : Model H), (heisenbergRep.left S).integrated v u = S.tmul v (r u) := by
  -- Translates of the vacuum are products, so their restrictions `K y` are bounded, and
  -- superposition gives `r`. On products the formula is `integrated_eq_smul`.
  let K (y : W) : Model H₂ :=
    (heisenbergOp (S.equiv.symm y).1 vacElem : Model H₁) 0 • heisenbergOp (S.equiv.symm y).2 vacElem
  have hK_bound (y : W) : ‖K y‖ ≤ ‖(vacElem : Model H₁)‖ * ‖(vacElem : Model H₂)‖ := by
    rw [norm_smul, heisenbergRep.norm_map, ← heisenbergRep.norm_map (S.equiv.symm y).1]
    exact mul_le_mul_of_nonneg_right (norm_apply_le 0 _) (norm_nonneg _)
  have h_cont : Continuous e₁ := IsVacuum.cont H₁
  have hK_cont : Continuous K := by
    simp only [K, heisenbergOp_apply, vacElem_apply]
    fun_prop
  obtain ⟨r, hr⟩ : ∃ r : Model H →L[ℂ] Model H₂, ∀ (M : Model H₂ →L[ℂ] ℂ) (N : Model H →L[ℂ] ℂ),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ u : Model H, M (r u) = N u :=
    exists_lift hK_cont hK_bound
  have h_apply (u : Model H) (b : W₂) : r u b = u (S.equiv (0, b)) := by
    refine hr (valueAt b) (valueAt (S.equiv (0, b))) (S.equiv.surjective.forall.mpr ?_) u
    rintro ⟨a, c⟩
    simp only [K, S.heisenbergOp_equiv_vacElem, valueAt_apply, IsVacuum.smul_apply, S.tmul_apply,
      S.equiv.symm_apply_apply]
  have h_tmul (v f : Model H₁) (w : Model H₂) :
      (heisenbergRep.left S).integrated v (S.tmul f w) = S.tmul v (r (S.tmul f w)) := by
    have h_restrict : r (S.tmul f w) = f 0 • w := by
      ext b
      rw [h_apply, S.tmul_apply, S.equiv.symm_apply_apply, IsVacuum.smul_apply]
    have h_intertwine (y : W₁) (f : Model H₁) :
        S.tmul.flip w (heisenbergRep.ρ y f) = (heisenbergRep.left S).ρ y (S.tmul.flip w f) := by
      simpa using (S.heisenbergOp_tmul f w (S.equiv (y, 0))).symm
    simpa [h_restrict] using
      (map_integrated heisenbergRep (S.tmul.flip w) v f h_intertwine).symm
  refine ⟨r, h_apply, fun v u ↦ ?_⟩
  suffices h_eq : (heisenbergRep.left S).integrated v = S.tmul v ∘L r by
    rw [h_eq, ContinuousLinearMap.comp_apply]
  refine hom_ext (S.equiv.surjective.forall.mpr ?_)
  rintro ⟨a, b⟩
  rw [S.heisenbergOp_equiv_vacElem]
  exact h_tmul v (heisenbergOp a vacElem) (heisenbergOp b vacElem)

end New.Heisenberg

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

end
end GRHReadable
end


