-- Prove2me | Definitions.hex_4a.hex_9b.Def_GRHReadableT074
-- name    : GRHReadableT074
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:22:20.717115+00:00
-- url     : https://prove2.me/theorems/4a9b743a-27e1-5ad5-9d9f-ed95c7355230
-- title:
--   Definitions bundle GRHReadableT074 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 26 declarations of that development: 2 definitions, 1 instance and 23 theorems. The definitions and types are `GRHReadable.New.IsLargeLevel.fixedSUnits`, `GRHReadable.New.IsLargeLevel.sUnits`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.Shimura.GoodReduction.GaussSums`, `Lib.Shimura.GoodReduction.MultiplicativeNorm`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`, `Lib.Shimura.ThetaNormality.NormalGeneration`, `Lib.Shimura.ThetaNormality.RiemannRelation`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`, `Lib.Shimura.Uniformisation.LieExponential`.
--
--   **Imports.** It imports the bundles `GRHReadableT046`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT058` and `GRHReadableT059` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT084`, `GRHReadableT088` and `GRHReadableT089`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049
import Definitions.hex_1b.hex_a9.Def_GRHReadableT058
import Definitions.hex_1a.hex_fd.Def_GRHReadableT059

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether

Let `K` be a number field and let `Γ` act as the Galois group of `Ω/K`, where `Ω` (`New.Ω`) is the
algebraic closure of `ℚ`. The first section treats complex conjugations in `Γ` and the symbols of
totally positive elements of `K`. The second section proves the second inequality for a Galois
extension `L / K`; the proof compares Dirichlet densities of primes of degree one. In the last
section `L` is the field cut out by a character `χ` of `Γ`; it treats local norms and Artin symbols,
proves Hasse's norm theorem in prime degree when the real places of `K` stay real in `L` and deduces
the Albert–Brauer–Hasse–Noether theorem.

## Main definitions and results

* `New.IsTotallyPositive.exists_resH2_cyclicClass_eq_zero`: the symbol of a totally positive `x`
  restricts to zero on an open subgroup containing every complex conjugation.
* `New.second_inequality`: for `L / K` Galois, an open subgroup `W` of the finite ideles that
  contains the totally positive principal ideles and the norms from `L` has index at most `[L : K]`.
  Each of its cosets contains the uniformiser idele `ϖ_v` for infinitely many `v` of prime norm
  (`New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`).
* `New.exists_hasPrimeDensity_addChar_uniformizer`: the values of a character `f` of the quotient by
  `W` at the `ϖ_v` have mean `1 - m` if `f` is trivial and `-m` otherwise, for some `m : ℕ`.
* `New.exists_localNorm_of_abelianLift_artinAt`: an element of a completion with trivial local
  symbol is a local norm.
* `New.albert_brauer_hasse_noether`: a class in H²(Γ, Ωˣ) is zero if it dies at every finite place
  and over a finite extension in which the real places stay real.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab: the Artin map to the abelianised decomposition
  group of the chosen place above v, followed by the map induced by inclusion.

## Relation to the literature

Known result: Global class field theory, comprising Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, with real places handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, with the auxiliary character chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

See also `Lib.ClassField.Places.LocalFields` and `Lib.ClassField.HeckeL.ContinuationAtOne`.
-/

/-!
## Symbols of totally positive elements at the real places

`New.IsComplexConj c` says that `c` acts as complex conjugation under some embedding of `Ω` in `ℂ`.
`New.cyclicClass _ χ w` is the class in `H²` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, which
stands for `δχ ∪ w`. For `w` coming from `x : Kˣ` with coefficients `Ωˣ`, it is the symbol `(χ, x)`.
-/

namespace New

open _root_.NumberField _root_.Complex _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteModule _root_.NumberField.ComplexEmbedding _root_.NeZero _root_.PadicInt _root_.Units _root_.NumberField.Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

omit [TopologicalSpace Γ] in
/-- The `l`-adic cyclotomic character `New.cyclotomicChar` is `-1` at a complex conjugation `c`
(`hc`). -/
lemma IsComplexConj.cyclotomicChar_eq_neg_one (hc : IsComplexConj c) (l : ℕ) [Fact (Nat.Prime l)] :
    cyclotomicChar Ω l c = -1 := by
  -- The value is `-1` modulo every `l ^ r`.
  refine ext (ext_of_toZModPow.mp fun r ↦ ?_)
  simpa [cyclotomicCharMod_prime_pow_eq, ← val_inj] using
    hc.cyclotomicCharMod_eq_neg_one (N := l ^ r)

end New

/-! ## The second inequality and equidistribution of primes in norm cosets -/

/-!
## Albert–Brauer–Hasse–Noether with a stronger hypothesis at real places

Γ is the Galois group of an algebraic closure Ω of a number field K, and χ is a character of Γ
(`New.QZChar`). L is the field cut out by χ, that is, the fixed field of its kernel. The local
symbol of x at v is `New.QZChar.abelianLift χ (New.artinAt Γ v x)`, and `New.adeleNorm` is the
adelic norm.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-! ### Selmer cocycles, `N`-units and split places -/

namespace IsLargeLevel

/-- The N-units of Ω: elements of Ω^× that are units in every valuation subring in which N does
not have valuation below 1. -/
def sUnits : Submodule ℤ (DiscreteUnits Ω) :=
  -- `x` lies in the unit group of every place `B` at which `N` is a unit
  Submodule.comap (LinearMap.const (R := ℤ) (M₂ := DiscreteUnits Ω) (ι := ClosurePlace))
    (Submodule.pi {B : ClosurePlace | B N = 1} fun B ↦ B.unitGroup.toAddSubgroup.toIntSubmodule)

/-- The N-units of the fixed field of U: the N-units of Ω that are fixed by U. -/
abbrev fixedSUnits : Submodule ℤ (DiscreteUnits Ω) := sUnits N ⊓ (unitsModule U.1.1).H0

/-! ### `N`-units of `K` and split primes -/

end IsLargeLevel

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic families of complex points, jets, uniformisations and theta coordinates

Except in `New.Uniformisation.hasSignature_iff`, where `O` is any commutative ring acting on `A`,
`O` is a valuation ring with fraction field `ℂ` (`New.ValuativeArc`), for example `ℂ` itself. This
file develops calculus for families of complex points of schemes over `O` without an
analytification: holomorphic families, jets and a chain rule. These notions are applied to a
uniformisation `V / L ≅ A(O)` of a commutative group scheme `A`, which yields a count of its torsion
points. The file also treats linear systems whose homogeneous coordinates are theta functions, and
their behaviour under operations on line bundles.

## Main definitions and results

* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: jets exist and are
  unique, and they obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`: on a smooth commutative group scheme, if `n • φ`
  is constant to first order in a direction, for some `n ≠ 0`, then so is `φ`.
* `New.Uniformisation.hasSignature_iff`: the condition `New.HasSignature` on the matrices of the
  action of `O` in algebraic coordinates holds iff the space `V` of a uniformisation has a common
  eigenvector `Y ≠ 0` of the maps `F a`, with eigenvalues `ρ a`, such that `F b - ρ c` maps `V` into
  the line of `Y`.
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: pull-back, power, translation and tensor product.
* `New.HasThetaCoords.riemannForm_eq_of_isFrame`: if `N ⊗ M⁻¹` has a frame, the Riemann forms and
  the multipliers of `N` and `M` agree, and along the family the frame is a constant times
  exp((B − B′)(z, z)/2)·θ′/θ.

Notions from other files:
* `New.PointFn`: a function on the points of a scheme X; it assigns to each point Spec R → X, for
  every ring R, an element of R, with no compatibility required.
* `New.LandsIn`: the point t : Spec R → X lands in the open U when all of Spec R maps into U.
* `New.IsAppellHumbert`: Appell–Humbert data (B, χ) for a lattice L: Re B is symmetric, and on L one
  has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), where E(u, v) = Im(B(u, v) − B(v, u))/(2π) is
  the Riemann form of B (`New.RealComplexForm.riemannForm`).
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with f(z + l) = χ(l)·exp(B(l,
  z) + B(l, l)/2)·f(z) for l in L.
* `New.LineBundle.IsHomogeneousCoords`, `New.LineBundle.IsLinearSystem`: v is a vector of
  homogeneous coordinates of the point t for the line bundle N when t lands in the chart U_j exactly
  when v_j is a unit, and then g_jk(t) = v_k/v_j. N is a linear system when each transition function
  g_ij is regular on U_i and zero at the points outside U_i, and the g_ij(t), j varying, are
  homogeneous coordinates of every point t of U_i.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ArcExtension` for sources.
-/

noncomputable section

namespace New

/-!
## Complex points over a valuation ring, holomorphic families and uniformisations

The analytic vocabulary for schemes over a valuation ring `O` with fraction field `ℂ`
(`New.ValuativeArc`; the case `O = ℂ` is included).
-/

section Uniformisation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.PointFn

/-! ### Valuation rings of `ℂ` and sections over them -/

open _root_.GRHReadable.New.ValuativeArc _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.UniversallyClosed _root_.CategoryTheory.CartesianMonoidalCategory

/-! ### Holomorphic families of points and their jets -/

/-! ### Uniformisations and theta coordinates -/

end Uniformisation

/-!
## Germs, jets and tangent vectors of families of complex points

Families `φ` of complex points of a scheme are treated without an analytification. Sections over an
open set are functions on ring-valued points (`New.PointFn.ofSection`), and they are pulled back
along `φ`. For `New.HolomorphicAt`, `Q` is analyticity at `w₀`.

* `New.HasGermAt.of_isHomogeneousCoords`, `New.HasGermAt.of_jointly_mono`: on a projective scheme,
  `HasGermAt` can be tested on homogeneous coordinates (`New.LineBundle.IsHomogeneousCoords`) or on
  maps that separate points.
* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: a holomorphic
  family has exactly one jet for each linear map on differentials, and jets obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`, `New.Uniformisation.hasSignature_iff`: on a
  smooth commutative group scheme, if `n • φ` is constant to first order in a direction for some
  `n ≠ 0`, so is `φ`; and the signature condition on the tangent action can be read on the space
  of a uniformisation.
-/

section HolomorphicFamily

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory _root_.Filter _root_.Topology _root_.CommRingCat _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.PointFn _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.ContinuousLinearMap _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

/-! ### Germs of families of points -/

section Germs

variable {X Y : Scheme} {ι : Type} {T : Type*} {U : X.Opens} {Q : (T → ℂ) → Prop}
  {N : LineBundle X ι} [TopologicalSpace T] {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : T}

namespace HasGermAt

variable [hQ : GermClass Q w₀] [Finite ι] {R : CommRingCat} {p : T → ι → ℂ}

/-- Let `W` be proper over `Spec R`, with finitely many maps `π l` to projectively embedded
schemes that together separate its points. A family `φ` of points of `W` over one complex point
`b` of `Spec R` has a germ of class `Q` at `w₀` as soon as each image `φ · ≫ π l` has one. -/
lemma of_jointly_mono {W : Over (Spec R)} [h_proper : IsProper W.hom] {Z : ι → Over (Spec R)}
    (π : ∀ l : ι, W ⟶ Z l) [h_emb : ∀ l : ι, HasProjEmbedding (Z l).hom]
    (h_sep : ∀ {C : Over (Spec R)} {x y : C ⟶ W}, (∀ l : ι, x ≫ π l = y ≫ π l) → x = y)
    {φ : T → (Spec (CommRingCat.of ℂ) ⟶ W.left)} {b : Spec (CommRingCat.of ℂ) ⟶ Spec R}
    (h_germ : ∀ l : ι, HasGermAt Q (fun w : T ↦ φ w ≫ (π l).left) w₀)
    (h_over : ∀ w : T, φ w ≫ W.hom = b) : HasGermAt Q φ w₀ := by
  -- The Segre product of the embeddings of the `Z l` embeds `W`; its coordinates are products of
  -- coordinates of the points `φ w ≫ π l`.
  have h_bundle (l : ι) : ∃ (ν : Type) (N : LineBundle (Z l).left ν),
      Finite ν ∧ N.IsProjEmbedding (Z l).hom := (hasProjEmbedding_iff _).mp (h_emb l)
  choose ν N ν_finite hN using h_bundle
  have h_coords (l : ι) : ∃ p : T → ν l → ℂ, (∀ i : ν l, Q fun w ↦ p w i) ∧
      ∀ᶠ w in 𝓝 w₀, (N l).IsHomogeneousCoords (φ w ≫ (π l).left) (p w) :=
    (h_germ l).exists_isHomogeneousCoords (hN l).isLinearSystem
  choose p hp lifts using h_coords
  refine of_isHomogeneousCoords (isProjEmbedding_pi π hN h_sep) (p := fun w i ↦ ∏ l, p l w (i l))
    (fun i ↦ ?_) ?_ h_over
  · -- A product is an analytic function of its factors.
    obtain ⟨-, p_comp⟩ := hQ.comp fun l ↦ hp l (i l)
    exact p_comp (g := fun q ↦ ∏ l, q l) (ContDiffAt.analyticAt (by fun_prop)) .rfl
  · -- Both clauses of `IsHomogeneousCoords` for the product follow factor by factor.
    filter_upwards [eventually_all.mpr lifts] with w lifts_w j
    have landsIn_iff (l : ι) :
        LandsIn (φ w ≫ (π l).left) ((N l).opens (j l)) ↔ IsUnit (p l w (j l)) :=
      (lifts_w l (j l)).left
    refine ⟨?_, fun k prod_unit ↦ ?_⟩
    · -- The point lands in the product chart iff it lands in the chart of every factor.
      simp [landsIn_iInf, landsIn_iff, Finset.prod_eq_zero_iff]
    · have transition_eq (l : ι) :
          (N l).transition (j l) (k l) (CommRingCat.of ℂ) (φ w ≫ (π l).left) =
            p l w (k l) * Ring.inverse (p l w (j l)) :=
        (lifts_w l (j l)).right (k l) (IsUnit.prod_univ_iff.mp prod_unit l)
      simp [transition_eq, Finset.prod_mul_distrib]

/-- Two families of class `Q` in a projective scheme `A` give a family of class `Q` in `A × A`. -/
lemma lift {A : Over (Spec ⟨ℂ⟩)} {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom)
    {φ ψ : T → ComplexPoint A} (hφ : HasGermAt Q (fun w : T ↦ (φ w).left) w₀)
    (hψ : HasGermAt Q (fun w : T ↦ (ψ w).left) w₀) :
    HasGermAt Q (fun w : T ↦ (CartesianMonoidalCategory.lift (φ w) (ψ w)).left) w₀ := by
  -- The two projections separate the points of the product, which is proper as `A` is.
  have h_proper : IsProper A.hom := hN.isProper
  refine of_jointly_mono ![fst A A, snd A A] (h_emb := fun _ ↦ ⟨hN⟩)
    (h_proper := inferInstanceAs (IsProper (pullback.fst A.hom A.hom ≫ A.hom)))
    (fun h_proj ↦ CartesianMonoidalCategory.hom_ext _ _ (h_proj 0) (h_proj 1))
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) fun w ↦ Over.w (CartesianMonoidalCategory.lift (φ w) (ψ w))
  · simpa only [Matrix.cons_val_zero, ← comp_left, lift_fst] using hφ
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, ← comp_left, lift_snd] using hψ

end HasGermAt

end Germs

/-! ### Immersions and tangent vectors of group schemes -/

end HolomorphicFamily

end New

/-!
## Linear lifts, lattice indices and counting torsion points

A uniformisation (`New.Uniformisation`) identifies the sections of A with V modulo its period
lattice `lattice`, the kernel of `expMap`.

* `New.Uniformisation.linear_ext`: a continuous ℂ-linear map into V is determined by its composite
  with the uniformising map.
* `New.relIndex_comap_eq_det_mul_conj_det`: for an injective ℂ-linear F preserving a lattice L, the
  index of L in F⁻¹(L) is |det F|².
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
-/

/-!
## Theta coordinates under operations on line bundles

Line bundles `New.LineBundle` are given by a cover and a cocycle; a section `w` is a family of
functions on points, one for each chart, and a frame is a section that vanishes nowhere.

* `New.Uniformisation.atGeneric_add`, `New.Uniformisation.atGeneric_add_of_mem`: on complex
  points the uniformising map turns addition into translation and is periodic for its lattice.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: theta coordinates under pull-back, powers, translation and tensor
  product.
* `New.HasThetaCoords.exists_theta_of_isSection`: a section of `N ⊗ M⁻¹` is given by a theta
  function of the quotient type.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.GaussSums
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.piTensor_apply _root_.GRHReadable.New.Fock.polyVector_apply _root_.GRHReadable.New.Fock.polyVector_injective _root_.GRHReadable.New.Fock.polyVector_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel

Let `V / L` be a complex torus with multiplications `F` by a ring `R` with involution and a
polarising hermitian form `B`. The hypothesis `New.ThetaTori.IsHermitianAction` gives the
compatibilities between these data.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction`: `B` is positive hermitian, its Riemann form is integral on `L`,
  `F (star a)` is adjoint to `F a`, and `star β = 1 - β`.
* `New.ThetaTori.IsHermitianAction.isAppellHumbert`: the canonical multiplier
  `New.ThetaTori.IsHermitianAction.multiplier` of `F β` gives Appell–Humbert data.
* `New.ThetaTori.IsHermitianAction.MulKernel`, `New.ThetaTori.IsHermitianAction.card_mulKernel`: the
  kernel `a⁻¹ L / L` of `a ≠ 0` on the torus has order `|det (F a)|²`.
* `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`: averaging normalised translates over
  this kernel against a character gives an eigenvector.
* `New.ThetaTori.IsHermitianAction.sum_conj_pow_four_eq_sum_pow_four`: a quadratic Gauss sum over
  `κ⁻¹ L / L` has a real fourth power.
* `New.ThetaTori.IsHermitianAction.isSelfAdjoint_quotMean_pow`: the mean of `x ↦ K(c̄ x, c x)` times
  `conj (det c̄)` has a real fourth power; unfolding writes the mean as a Gauss sum times a Gaussian
  integral.

Notions from other files:
* `New.RealComplexForm.riemannForm`: The Riemann form of B: the alternating real form
  E(u, v) = Im(B(u,v) − B(v,u))/(2π).
* `New.ThetaTori.normalizedShift`: The twisted translation `New.RealComplexForm.thetaShift`,
  f ↦ (z ↦ exp(−B(x, z) − B(x, x)/2) f(z + x)), divided by the canonical multiplier at x.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.IsAppellHumbert.poincareSeries`:
  K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l), the sum of the terms
  `New.IsAppellHumbert.poincareTerm`.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

/-!
## Gauss sums and the mean of the Poincaré kernel

Here `K = h.isAppellHumbert.poincareSeries` is the Poincaré kernel for the multiplier
`h.multiplier`, and `New.quotMean` is the mean over `V / L` (total mass one).
-/

namespace New.ThetaTori.IsHermitianAction

open _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexOrder _root_.QuotientAddGroup _root_.Fintype _root_.GRHReadable.New.Fock

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
  (h : IsHermitianAction L B F β) {x y : V}

/-- The fourth power of a Gauss sum is real. Let `h` be hermitian data, `κ ≠ 0`, and let `q` be a
function on the finite group `κ⁻¹ L / L` with `q z = exp (B x (F r x))` for every lift `x ∈ κ⁻¹ L`
of `z`. Then the sums of `q` and of its complex conjugate have the same fourth power. -/
lemma sum_conj_pow_four_eq_sum_pow_four [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]
    {κ r : R} [NeZero κ] (q : h.MulKernel κ → ℂ)
    (hq : ∀ x : h.divLattice κ, q x = exp (B x (F r x))) :
    (∑ z : h.MulKernel κ, conj (q z)) ^ 4 = (∑ z : h.MulKernel κ, q z) ^ 4 := by
  -- With `N` the order of the group, `q z ^ N ^ 2 = 1`, so `conj (q z) = q z ^ (N ^ 2 - 1)`. Write
  -- `N ^ 2 - 1` as a sum of four squares; the quaternion matrix `M` with `M Mᵀ = N ^ 2 - 1`
  -- permutes the quadruples `p`, and it turns the product of the `q (p i)` into its
  -- `(N ^ 2 - 1)`-th power.
  set N : ℕ := card (h.MulKernel κ) with hN
  have q_pow (z : h.MulKernel κ) : q z ^ N ^ 2 = 1 := by
    obtain ⟨x, rfl⟩ := mk_surjective z
    -- Both `N • x` and `0` are lifts of `0`.
    have h_one : exp (B (N • x) (F r (N • x))) = 1 := by
      simpa [hN, hq, ← mk_zero] using (hq (N • x)).symm
    simpa [hq, sq, ← exp_nsmul, pow_mul] using h_one
  have q_conj (z : h.MulKernel κ) : conj (q z) = q z ^ (N ^ 2 - 1) := by
    -- `q z` is a root of unity, so its conjugate is its inverse `q z ^ (N ^ 2 - 1)`
    have h_mul : q z ^ (N ^ 2 - 1) * q z = 1 := by simpa [pow_sub_one_mul, hN] using q_pow z
    rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one (q_pow z) (by simp [hN])),
      inv_eq_of_mul_eq_one_left h_mul]
  obtain ⟨a, b, c, d, h_sq⟩ := (N ^ 2 - 1).sum_four_squares
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![(a : ℤ), b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]
  -- On a group killed by `N`, `M Mᵀ = N ^ 2 - 1` acts as `-1`, so `-Mᵀ` is a right inverse of `M`.
  have M_surj : Function.Surjective fun p : Fin 4 → h.MulKernel κ ↦ M • p := by
    refine fun p ↦ ⟨-Mᵀ • p, funext fun j ↦ ?_⟩
    calc (M • -Mᵀ • p) j = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • -p j := by
          fin_cases j <;> simp [M, Fin.sum_univ_four] <;> module
      -- `↓`: rewrite by `h_sq` before simp takes the sum of squares apart
      _ = p j := by simp [↓h_sq, hN, sq, sub_nsmul, NeZero.one_le, mul_smul]
  have prod_M (p : Fin 4 → h.MulKernel κ) : ∏ i, q (p i) ^ (N ^ 2 - 1) = ∏ i, q ((M • p) i) := by
    obtain ⟨y, rfl⟩ := mk_surjective.comp_left p
    -- Expand both exponents; since `Mᵀ M = N ^ 2 - 1` as well, the mixed terms cancel.
    simp [← mk_zsmul, ← mk_add, hq, ← h_sq, ← Complex.exp_nsmul, ← exp_sum, M, Fin.sum_univ_four]
    grind
  simp only [q_conj, sum_pow, prod_M]
  exact Finset.sum_bijective (fun p ↦ M • p) (Finite.surjective_iff_bijective.mp M_surj)
    (by simp) (by simp)

include h

variable [IsFullRankLattice L] [IsDomain R] [Module.Finite ℤ R]

-- `seal Finset.sum` keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For hermitian data `h` and `κ = c - star c ≠ 0`, with `α = star β * κ - c`: the Poincaré
kernel `K(c̄ x, c x)` is the sum over `l ∈ L` of the Gauss sums
`∑ z, exp (B z (F (κ α) z)) * exp (B w (F (κ c) w))`, `w = l + x + z`, over representatives `z` of
`κ⁻¹ L / L`. -/
lemma hasSum_poincareSeries_mulKernel {c κ : R} [NeZero κ] (hκ : κ = c - star c) (x : V) :
    HasSum (fun l : L ↦ ∑ z : h.MulKernel κ,
        exp (B z.out (F (κ * (star β * κ - c)) z.out)) *
          exp (B ((l : V) + x + z.out) (F (κ * c) ((l : V) + x + z.out))))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) := by
  obtain ⟨h_summable, -, -, -, -⟩ := h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    h.pos
  -- `(l, z) ↦ z.out + l` identifies `L × κ⁻¹ L / L` with `κ⁻¹ L` (representatives of the classes)
  let e_rep : L × h.MulKernel κ ≃ h.divLattice κ :=
    ((preimageMkEquivAddSubgroupProdSet (L.toAddSubgroup.addSubgroupOf (h.divLattice κ))
        Set.univ).trans
      (.prodCongr (L.toAddSubgroup.addSubgroupOfEquivOfLe (h.map_mem κ)).toEquiv
        (Equiv.Set.univ _))).symm.trans (Equiv.Set.univ _)
  -- and multiplication by `κ` identifies `κ⁻¹ L` with `L`
  let e_mul : h.divLattice κ ≃ L :=
    (LinearEquiv.ofInjectiveEndo _ (action_injective κ)).subtypeEquivOfSubtype
  -- the series of `K(c̄ x, c x)`, reindexed by `(l, z) ↦ κ (z.out + l)`, summed over the fibres
  have h_reindexed : HasSum (fun p : L × h.MulKernel κ ↦
      h.isAppellHumbert.poincareTerm (F (star c) x) (F c x) (e_mul (e_rep p)))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) :=
    (e_rep.trans e_mul).hasSum_iff.mpr (h_summable _ _).hasSum
  refine h_reindexed.prod_fiberwise fun l ↦ (hasSum_fintype _).congr_fun fun z ↦ ?_
  -- The term of index `κ w`, `w = z.out + l`, is `exp (B w (F (κ α) w)) * exp (B v (F (κ c) v))`,
  -- `v = w + x`: compare the exponents.
  change h.isAppellHumbert.poincareTerm _ _ ⟨F κ (z.out + l), _⟩ = _
  -- `↓`: apply the class invariance of the Gauss factor before simp unfolds the exponentials
  simp [↓h.exp_mul_sub_eq_of_sub_mem hκ _ (z.out + l), ← exp_add, h.multiplier_eq_exp, ← exp_sub,
    hκ, h.adjoint, action_comm, IsAppellHumbert.poincareTerm]
  grind

/-- Let `h` say that `B` is a positive definite hermitian form whose Riemann form is integral on the
full-rank lattice `L`, and that `F` is an action of `R` preserving `L` with `F (star a)` adjoint to
`F a` and `star β = 1 - β`. Let `K(x, y) = ∑_{l ∈ L} exp(B(x, y - x + l) - B(l, y) - B(l,
l)/2) / χ(l)` be the Poincaré series of the Appell–Humbert data `h.isAppellHumbert`, and let
`κ = c - star c` be non-zero. Then the mean over `V / L` of `x ↦ K(c̄ x, c x)`, where `c̄ = star c`,
times the complex conjugate of the determinant of `F c̄` on `V`, has a real fourth power. -/
lemma isSelfAdjoint_quotMean_pow (c : R) {κ : R} [NeZero κ] (hκ : κ = c - star c) :
    IsSelfAdjoint
      ((quotMean L.toAddSubgroup
          (fun x : V ↦ h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) *
        conj (F (star c)).det) ^ 4) := by
  -- Write the terms of the series as `l = κ z`, `z ∈ κ⁻¹ L`. Unfolding turns the mean into a Gauss
  -- sum over `h.MulKernel κ` times a Gaussian integral over `V`, divided by the covolume of `L`.
  -- The integral is `1 / conj (det (M κ) * det c̄)`, with `M κ` the matrix of `B x (κ y)`; the
  -- Gauss sum and `det (M κ)` have real fourth powers.
  borelize V
  -- `μ` is Lebesgue measure on `V` in the coordinates `e` of a basis `b`, divided by `π ^ dim V`.
  let b : Basis (Fin (finrank ℂ V)) ℂ V := finBasis ℂ V
  let e : (Fin (finrank ℂ V) → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  let μ : Measure V := (normalizedVolume _).map e
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have : IsFiniteMeasure (L.toAddSubgroup.quotMeasure μ) :=
    isFiniteMeasure_addOrbitMeasure μ isCocompact_of_isFullRankLattice
  -- `M a` is the matrix of the form `(x, y) ↦ B x (a y)` in the basis `b`.
  let M (a : R) : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (.pi (fun i ↦ B (b i)) ∘ₗ (F a).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).toMatrix'
  have M_adj (a : R) : (M a)ᴴ = M (star a) := by ext; simp [M, e, ← h.conj_symm, h.adjoint]
  have M_form (a : R) (x : Fin (finrank ℂ V) → ℂ) :
      star x ⬝ᵥ M a *ᵥ x = conj (B (F a (e x)) (e x)) := by
    simp [M, e, dotProduct, ← h.conj_symm]
  have M_mul : M (κ * star c) = M κ * (F (star c)).toMatrix b b := by
    -- `F (κ c̄) = F κ ∘ F c̄`, and the matrix of a composite is the product
    refine .trans ?_ (LinearMap.toMatrix'_mul ..)
    ext; simp [M, e]
  -- Since `κ c̄ + κ̄ c = κ̄ κ`, this hermitian form is `B (κ x) (κ x)`.
  have h_pos : ((M (κ * star c))ᴴ + (M (κ * star c))ᴴᴴ).PosDef := by
    refine .of_dotProduct_mulVec_pos (isHermitian_add_transpose_self _) fun x _ ↦ ?_
    have hx : F κ (e x) ≠ 0 := by simpa [map_eq_zero_iff, action_injective]
    refine (zero_lt_real.mpr (h.pos _ hx)).trans_eq ?_
    simp [re_eq_add_conj, h.adjoint, ← h.conj_symm, M_adj, M_form, hκ, add_mulVec]
    ring
  obtain ⟨h_det_M, h_det_c⟩ : (M κ).det ≠ 0 ∧ (F (star c)).det ≠ 0 := by
    simpa [M_mul, and_comm] using IsAccretive.det_ne_zero h_pos
  -- `M κ` is skew-hermitian, as `κ̄ = -κ`.
  have h_real : conj (M κ).det ^ 4 = (M κ).det ^ 4 := by
    have h_star : star κ = -κ := by rw [hκ, star_sub, star_star, neg_sub]
    have h_skew : (M κ)ᴴ = -M κ := by rw [M_adj, h_star]; ext; simp [M]
    have h_four : (M κ)ᴴ ^ 4 = M κ ^ 4 := by rw [h_skew, Even.neg_pow (by decide)]
    simpa [det_pow] using congrArg det h_four
  -- `g c` is the Gaussian, and `g α` below gives the terms of the Gauss sum.
  let g (a : R) (x : V) : ℂ := exp (B x (F (κ * a) x))
  have h_gauss : ∫ x, g c x ∂μ = (conj (M κ).det)⁻¹ * (conj (F (star c)).det)⁻¹ := by
    -- This is `integral_gauss` for `(M (κ * star c))ᴴ = -M (κ * c)`.
    refine .trans ?_ ((integral_gauss h_pos 0).trans (by simp [M_mul]))
    simp (disch := fun_prop) [μ, integral_map, g, ← h.conj_symm, M_adj, M_form, hκ]
  have h_gauss_ne : ∫ x, g c x ∂μ ≠ 0 := by simp [h_gauss, h_det_M, h_det_c]
  have h_intg (z : V) (c' : ℂ) : Integrable (fun x ↦ c' * g c (x + z)) μ :=
    ((Integrable.of_integral_ne_zero h_gauss_ne).comp_add_right z).const_mul c'
  let α : R := star β * κ - c
  have h_sum (x : V) : HasSum (fun l : L ↦ ∑ z : h.MulKernel κ, g α z.out * g c (l + x + z.out))
      (h.isAppellHumbert.poincareSeries (F (star c) x) (F c x)) :=
    h.hasSum_poincareSeries_mulKernel hκ x
  -- Unfold: the mean of a sum over `L` is the integral over `V` divided by the covolume.
  rw [quotMean_tsum_eq_integral _ μ (integrable_finsetSum _ fun _ _ ↦ h_intg ..)
    (by simpa using h.isContPeriodic_poincareSeries c 0) h_sum]
  have h_sum_real :
      (∑ z : h.MulKernel κ, conj (g α z.out)) ^ 4 = (∑ z : h.MulKernel κ, g α z.out) ^ 4 :=
    -- on `κ⁻¹ L` the factor `g α` depends only on the class modulo `L`
    h.sum_conj_pow_four_eq_sum_pow_four (fun z ↦ g α z.out) fun x ↦
      h.exp_mul_sub_eq_of_sub_mem hκ _ x (eq_iff_sub_mem.mp (out_eq' (x : h.MulKernel κ)))
  -- Each translated Gaussian has the integral `h_gauss`, so the integral of the sum is the Gauss
  -- sum times that integral.
  have h_int_sum : ∫ x, ∑ z : h.MulKernel κ, g α z.out * g c (x + z.out) ∂μ =
      (∑ z : h.MulKernel κ, g α z.out) * ∫ x, g c x ∂μ := by
    rw [integral_finsetSum _ fun z _ ↦ h_intg z.out (g α z.out), Finset.sum_mul]
    simp [integral_const_mul, integral_add_right_eq_self (g c)]
  -- `conj (det c̄)` cancels; the covolume is real, and the Gauss sum and `det (M κ)` have real
  -- fourth powers.
  rw [h_int_sum, h_gauss, smul_mul_assoc, mul_assoc, inv_mul_cancel_right₀ (by simpa using h_det_c)]
  simp [IsSelfAdjoint, mul_pow, h_sum_real, h_real]

end New.ThetaTori.IsHermitianAction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaNormality.NormalGeneration
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonality of theta translates and balls of integral theta functions

Theta functions for a full lattice `L` with Appell–Humbert data with positive Riemann form
(`New.IsPosRiemann`) are acted on by the translations `New.RealComplexForm.thetaShift B a` by the
dual lattice. The file proves an orthogonality relation for these translates. It then studies the
balls of a sup norm ‖f‖ on theta functions, built from the values at torsion points.

## Main definitions and results

* `New.IsAppellHumbert.sum_shift_mul_shift`: the orthogonality relation for the translates of two
  theta functions.
* `New.IsAppellHumbert.exists_proportional_orbit_lattice`: over a valuation ring of `ℂ`, the modules
  generated by the translates of two finite families are proportional. This needs that neither
  family is zero. It also needs a natural number that is a unit of the ring and kills the dual
  lattice modulo `L`.
* `New.ThetaTori.HasGoodReduction.normBall`: the theta functions of norm at most ‖f‖.
* `New.ThetaTori.HasGoodReduction.mem_of_mem_normBall` (from
  `New.ThetaTori.HasGoodReduction.exists_smul_thetaNorm_eq`): if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ), L₀ ⊇ L, a module that contains the translates
  `New.RealComplexForm.thetaShift B u f` of f by the dual of L₀ contains the theta functions for
  (L₀, B, ζ) in the ball of f. The later results rest on this.
* `New.ThetaTori.HasGoodReduction.normBall_pow_pow`: if f is also a theta function for an
  Appell–Humbert datum (L₀, B, ζ) with L₀ ⊇ L/r, the r ^ j-th power of the ball of f is the ball of
  f ^ r ^ j.
* `New.ThetaTori.HasGoodReduction.finrank_reduction_eq`: the reduction of a finitely generated ball
  has dimension dim `New.RealComplexForm.thetaSpace`.

Notions from other files:
* `New.RealComplexForm.thetaShift`: The twisted translation by `a`, a complex-linear map on all
  functions `V → ℂ`: `thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)`.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.ThetaTori.IsAmpleType`: (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and
  χ has finite order on L: χⁿ = 1 there for some n ≠ 0.

## Relation to the literature

Known result: Schur orthogonality for the theta group of a polarised complex torus. This is
`New.IsAppellHumbert.sum_shift_mul_shift`.

See also `Lib.Shimura.ThetaNormality.RiemannRelation` and
`Lib.Shimura.ComplexTheta.DimensionFormula`.
-/

/-!
## Orthogonality of theta translates and proportional orbit lattices

The translations `New.RealComplexForm.thetaShift B a` by the dual lattice
`New.RealComplexForm.dualLattice` act on the theta functions `New.RealComplexForm.thetaSpace`, a
space whose dimension is the square root of the index of `L` in the dual lattice. The results of
this section are for Appell–Humbert data (`New.IsAppellHumbert`) with positive Riemann form
(`New.IsPosRiemann`) on a full lattice `L`.
-/

/-!
## Balls of the theta norm under good reduction

Theta functions for (L, B, χ) on V carry a sup norm ‖f‖ = `New.ThetaTori.LatticeForm.thetaNorm`, the
supremum over the torsion points x of V/L of the valuation v of the value
`New.RealComplexForm.thetaShift B x f 0`. The standing hypothesis is
`New.ThetaTori.HasGoodReduction`: the datum is of ample type, the norm is multiplicative, a natural
number that is a v-unit maps the dual lattice `New.RealComplexForm.dualLattice` into L, and r > 1 is
a v-unit.
-/

namespace New.ThetaTori

open _root_.Module _root_.Submodule _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.Valuation _root_.Valuation _root_.MvPolynomial _root_.GRHReadable.Set _root_.Set _root_.IsLocalRing _root_.Module.IsLocalRing

variable {ι V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} {B : LatticeForm L} {χ g : V → ℂ} {u : V} {f : V → ℂ}
  {v : Valuation ℂ ℝ≥0} {r a : ℕ} {M : Submodule v.valuationSubring (V → ℂ)} (R : Type*)
  {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) (m : ℕ)

variable [IsFullRankLattice L]

namespace HasGoodReduction

variable (G : HasGoodReduction B χ v r)

include G

/-! ### Consequences of good reduction -/

variable (hf : f ∈ B.thetaSpace χ) (hf_ne : f ≠ 0) {L₀ : Submodule ℤ V} {ζ : V → ℂ}

/-! ### Modules containing the translates of f; normal generation -/

include G hf

/-! ### Reduction of a ball -/

variable {W : Type} [AddCommGroup W] [Module v.valuationSubring W]
  {ballMap : W →ₗ[v.valuationSubring] V → ℂ}

include hf_ne

attribute [local simp] _root_.GRHReadable.New.ThetaTori.HasGoodReduction.mem_normBall
omit G hf hf_ne in
/-- The reduction of a ball has the dimension of the space of theta functions.

Let `L` be a full lattice in the complex vector space `V`, `B` a form for `L`, `χ : V → ℂ` a
multiplier, and `v` a valuation on `ℂ` with valuation ring `O`. Write `‖g‖ = B.thetaNorm v g` for
the supremum of `v (B.thetaShift x g 0)` over the torsion points `x` of `V/L`. Assume good
reduction (`G`): `(L, B, χ)` is of ample type, the norm is multiplicative, some natural number `N`
with `v N = 1` maps the dual lattice into `L`, and `r > 1` has `v r = 1`. Let `f ≠ 0` be a theta
function for `(L, B, χ)`, and let `ballMap` be an `O`-linear map from a finite `O`-module `W` onto
the ball `G.normBall f` of the theta functions `g` with `‖g‖ ≤ ‖f‖`. Let `φ` be a ring map from `O`
onto a field `k`, and `reduction` a `φ`-semilinear map from `W` to a `k`-vector space `Q` that
vanishes at `w` exactly when `‖ballMap w‖ < ‖f‖`. Then the `k`-span of the image of `reduction`
has the dimension over `k` that the space `B.thetaSpace χ` of theta functions has over `ℂ`. -/
lemma finrank_reduction_eq (G : HasGoodReduction B χ v r) (hf : f ∈ B.thetaSpace χ)
    (hf_ne : f ≠ 0) {W : Type} [AddCommGroup W] [Module v.valuationSubring W]
    {ballMap : W →ₗ[v.valuationSubring] V → ℂ} (h_range : ballMap.range = G.normBall f)
    {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q] [Module.Finite v.valuationSubring W]
    {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ) {reduction : W →ₛₗ[φ] Q}
    (h_zero : ∀ w : W, reduction w = 0 ↔ B.thetaNorm v (ballMap w) < B.thetaNorm v f) :
    finrank k (span k (range reduction)) = finrank ℂ (B.thetaSpace χ) := by
  -- The ball is finitely generated and torsion free over the valuation ring, hence free. A basis
  -- `b` of it spans `B.thetaSpace χ` over `ℂ`, and its reduction is a basis of the image
  -- of `reduction`.
  have h_flat : Flat v.valuationSubring ballMap.range :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have h_free : Free v.valuationSubring ballMap.range := free_of_flat_of_isLocalRing
  have h_surj : RingHomSurjective φ := ⟨hφ⟩
  have h_flat_ℂ : Flat v.valuationSubring ℂ :=
    IsLocalization.flat ℂ (nonZeroDivisors v.valuationSubring)
  let b : Basis (Fin (finrank v.valuationSubring ballMap.range)) v.valuationSubring ballMap.range :=
    finBasis v.valuationSubring ballMap.range
  have h_span : span ℂ (ballMap.range : Set (V → ℂ)) = B.thetaSpace χ := by
    refine span_eq_of_le _ (fun z hz ↦ (G.mem_normBall.mp (h_range.le hz)).left) fun g hg ↦ ?_
    -- Every theta function is a multiple of an element of the ball.
    obtain ⟨c, z, hz, rfl, -⟩ : ∃ c : ℂ, ∃ z ∈ G.normBall f,
        g = c • z ∧ B.thetaNorm v g = v c * B.thetaNorm v f :=
      G.exists_eq_smul_normBall hf hf_ne hg
    exact smul_mem _ c (subset_span (h_range.ge hz))
  -- `reduction` factors through `W ⧸ ker ballMap`, which `e` identifies with the ball; `red` is the
  -- induced map.
  have h_ker : ballMap.ker ≤ reduction.ker := fun w hw ↦ by
    simp [h_zero, LinearMap.mem_ker.mp hw, G.thetaNorm_pos hf hf_ne]
  let red : W ⧸ ballMap.ker →ₛₗ[φ] Q := ballMap.ker.liftQ reduction h_ker
  let e : ballMap.range ≃ₗ[v.valuationSubring] W ⧸ ballMap.ker := ballMap.quotKerEquivRange.symm
  have h_image : reduction.range = span k (range (red ∘ b.map e)) := by
    rw [← ballMap.ker.range_liftQ reduction h_ker, LinearMap.range_eq_map, ← (b.map e).span_eq,
      map_span, ← range_comp]
  -- An element killed by `red` is `a • z` with `v a < 1` and `z` in the ball, so its coordinates
  -- lie in the maximal ideal, the kernel of `φ`.
  have h_coord (t : ballMap.range) (ht : red (e t) = 0)
      (i : Fin (finrank v.valuationSubring ballMap.range)) :
      φ (b.repr t i) = 0 := by
    obtain ⟨_, w, rfl⟩ := t
    have h_e : e ⟨ballMap w, w, rfl⟩ = ballMap.ker.mkQ w :=
      ballMap.quotKerEquivRange_symm_apply_image w ⟨w, rfl⟩
    -- `red (e t)` is `reduction w`, so `ballMap w` has norm less than `f`.
    replace ht : B.thetaNorm v (ballMap w) < B.thetaNorm v f := by simpa [red, h_e, h_zero] using ht
    obtain ⟨a, z, hz, hw, h_norm⟩ : ∃ a : ℂ, ∃ z ∈ G.normBall f,
        ballMap w = a • z ∧ B.thetaNorm v (ballMap w) = v a * B.thetaNorm v f :=
      G.exists_eq_smul_normBall hf hf_ne (G.mem_normBall.mp (h_range.le ⟨w, rfl⟩)).left
    have ha : v a < 1 := by simpa [h_norm, G.thetaNorm_pos hf hf_ne] using ht
    have ha_red : φ ⟨a, ha.le⟩ = 0 := (ker_eq_maximalIdeal φ hφ).ge (v.mem_maximalIdeal_iff.mpr ha)
    have h_repr : b.repr ⟨a • z, w, hw⟩ =
        (⟨a, ha.le⟩ : v.valuationSubring) • b.repr ⟨z, h_range.ge hz⟩ :=
      b.repr.map_smul ⟨a, ha.le⟩ ⟨z, h_range.ge hz⟩
    simp [hw, h_repr, ha_red]
  have h_indep : LinearIndependent k (red ∘ b.map e) := by
    rw [Fintype.linearIndependent_iff]
    -- As φ is onto, the coefficients are φ of the coordinates of some t in the ball.
    have h_lift : Function.Surjective fun t : ballMap.range ↦ φ ∘ b.equivFun t :=
      hφ.comp_left.comp b.equivFun.surjective
    refine h_lift.forall.mpr fun t ht i ↦ h_coord t ?_ i
    simpa [← map_smulₛₗ, ← map_smul, ← map_sum] using ht
  -- Both sides are the rank of the ball; on the right, `ℂ` is flat over the valuation ring.
  calc
    finrank k (span k (range reduction)) = finrank v.valuationSubring ballMap.range := by
      rw [← reduction.coe_range, span_eq, h_image, finrank_span_eq_card h_indep, Fintype.card_fin]
    _ = finrank ℂ (span ℂ (ballMap.range : Set (V → ℂ))) := by simp
    _ = finrank ℂ (B.thetaSpace χ) := by rw [h_span]

/-- Values at points meeting every class of the dual lattice modulo L detect the reduction. Here L
is a full lattice in the complex vector space V, B a form for it, χ and f functions V → ℂ, and v a
valuation on ℂ. Under good reduction (`G`), let f ≠ 0 be a theta function (`hf`, `hf_ne`),
`ballMap` a linear map of W onto the ball of f (`h_range`), every point of the dual lattice
congruent modulo L to some `pt b` (`hpt_cover`), and `scaled b` a primitive integral scaling of
(ballMap w (pt b))_w with a unit coordinate (`h_scaled`). Then ‖ballMap w₀‖ < ‖f‖ if and only if
`scaled b w₀` is a non-unit for all b. -/
lemma thetaNorm_lt_iff_coords (h_range : ballMap.range = G.normBall f) {I : Sort*} {pt : I → V}
    (hpt_cover : ∀ u : B.dualLattice, ∃ b : I, pt b - u ∈ L) {scaled : I → W → v.valuationSubring}
    (h_scaled : ∀ b : I, IsIntegralCoords (fun w : W ↦ ballMap w (pt b)) (scaled b)) (w₀ : W) :
    B.thetaNorm v (ballMap w₀) < B.thetaNorm v f ↔ ∀ b : I, v (scaled b w₀) < 1 := by
  -- Every y in the ball has integral scaled values y (pt b) / s b. If ‖ballMap w₀‖ < ‖f‖, then
  -- ballMap w₀ is a non-unit times such a y. Conversely, if all scaled b w₀ are non-units but
  -- ‖f‖ ≤ ‖ballMap w₀‖, then by `mem_of_mem_normBall` the whole ball has non-unit scaled values at
  -- pt b, although scaled b has a unit coordinate.
  have h_coords : ∀ b : I, ∃ s : ℂ,
      (∀ w : W, (scaled b w : ℂ) = ballMap w (pt b) / s) ∧ ∃ c : W, v (scaled b c) = 1 := by
    simpa only [IsIntegralCoords] using h_scaled
  choose s hp_eq c hc using h_coords
  have h_ball_mem (i : W) : ballMap i ∈ G.normBall f := h_range.le ⟨i, rfl⟩
  have hw₀_theta : ballMap w₀ ∈ B.thetaSpace χ := (G.mem_normBall.mp (h_ball_mem w₀)).left
  have h_int (b : I) (y : V → ℂ) (hy : y ∈ G.normBall f) : v (y (pt b) / s b) ≤ 1 := by
    obtain ⟨i, rfl⟩ := h_range.ge hy
    simpa [← hp_eq, v.mem_valuationSubring_iff] using (scaled b i).prop
  constructor
  · intro h_lt b
    obtain ⟨γ, y, hy, h_eq, hγ⟩ := G.exists_eq_smul_normBall hf hf_ne hw₀_theta
    have hγ_lt : v γ < 1 := by simpa [hγ, G.thetaNorm_pos hf hf_ne] using h_lt
    have hp_mul : (scaled b w₀ : ℂ) = γ * (y (pt b) / s b) := by simp [hp_eq, h_eq, mul_div_assoc]
    rw [hp_mul, map_mul]
    exact mul_lt_one_of_lt_of_le hγ_lt (h_int b y hy)
  intro h_small
  by_contra h_norm
  -- Take a point pt b in L; N consists of the functions whose scaled value there is a non-unit.
  obtain ⟨b, hb⟩ : ∃ b : I, pt b ∈ L := by simpa using hpt_cover 0
  set N : Submodule v.valuationSubring (V → ℂ) :=
    comap (.smulRight (.proj (pt b)) (s b)⁻¹) (v.ltSubmodule 1)
  -- By the definitions of `comap` and `ltSubmodule`.
  have mem_N (y : V → ℂ) : y ∈ N ↔ v (y (pt b) / s b) < 1 := .rfl
  have h_shift_mem (u : V) (hu : u ∈ B.dualLattice) : B.thetaShift u (ballMap w₀) ∈ N := by
    -- pt b + u is congruent to some pt d, and by quasi-periodicity the values there differ by a
    -- factor common to all ballMap i.
    obtain ⟨d, hd : pt d - (pt b + u) ∈ L⟩ :=
      hpt_cover ⟨pt b + u, add_mem (G.le_dualLattice hb) hu⟩
    set l : V := pt d - (pt b + u) with hl
    have h_quasi (i : W) :
        ballMap i (pt d) =
          χ l * Complex.exp (B l (pt b + u) + B l l / 2) * ballMap i (pt b + u) := by
      simpa only [hl, add_sub_cancel] using
        (G.mem_normBall.mp (h_ball_mem i)).left.2 l hd (pt b + u)

    have h_shift_val (i : W) :
        B.thetaShift u (ballMap i) (pt b) =
          Complex.exp (-(B u (pt b) + B u u / 2)) * ballMap i (pt b + u) := by simp [thetaShift]
    -- So the shifted values at pt b are proportional to scaled d, whose coordinate c d is a unit.
    have h_cross : scaled d (c d) * (B.thetaShift u (ballMap w₀) (pt b) / s b) =
        scaled d w₀ * (B.thetaShift u (ballMap (c d)) (pt b) / s b) := by
      simp only [hp_eq, h_quasi, h_shift_val]
      ring
    rw [mem_N]
    calc
      _ = v (scaled d w₀) * v (B.thetaShift u (ballMap (c d)) (pt b) / s b) := by
        rw [← map_mul, ← h_cross, map_mul, hc, one_mul]
      _ < 1 :=
        mul_lt_one_of_lt_of_le (h_small d)
          (h_int b _ (G.thetaShift_mem_normBall hu (h_ball_mem (c d))))
  obtain ⟨hc_theta, hc_le⟩ := G.mem_normBall.mp (h_ball_mem (c b))
  have h_ball : ballMap (c b) ∈ G.normBall (ballMap w₀) :=
    G.mem_normBall.mpr ⟨hc_theta, hc_le.trans (not_lt.mp h_norm)⟩
  have h_mem : ballMap (c b) ∈ N :=
    G.mem_of_mem_normBall hw₀_theta le_rfl G.isAppellHumbert hw₀_theta hc_theta h_shift_mem h_ball
  have h_unit : v (ballMap (c b) (pt b) / s b) = 1 := by rw [← hp_eq, hc]
  exact ((mem_N (ballMap (c b))).mp h_mem).ne h_unit

end HasGoodReduction

end New.ThetaTori
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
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

namespace PEL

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

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

namespace ThetaTori

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E} {V : Type} [FinComplexSpace V]
  (x : PeriodMap D g ℓ V) {s t : D.dualTorsion} {u : V} {S : AddSubgroup (AdelicTorsion E D.Index)}
  {S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

attribute [local semireducible] _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord in
/-- For a unit `m = ±1` of ℤ, there is a constant `ε`, independent of `z` and `t`, with
`θ_t(m z) = ε · θ_{m t}(z)` for all `z ∈ V` and `t ∈ T`. So up to a single scalar, `-1` permutes the
theta coordinates by `t ↦ -t`. -/
lemma exists_thetaCoord_sign_smul (m : ℤˣ) :
    ∃ ε : ℂ, ∀ (z : V) (t : D.dualTorsion),
      x.thetaCoord t (m.val • z) = ε * x.thetaCoord (m.val • t) z := by
  rcases Int.units_eq_one_or m with rfl | rfl
  · exact ⟨1, by simp⟩
  · -- `z ↦ x.lagrangianTheta (-z)` is again a theta function for `x.latticeOver D.lagrangian`, so a
    -- multiple of `x.lagrangianTheta`.
    obtain ⟨h_diff, h_eq⟩ := x.lagrangianTheta_mem_thetaSpace_lagrangian
    have h_neg : (fun z : V ↦ x.lagrangianTheta (-z)) ∈
        x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier := by
      refine ⟨h_diff.comp differentiable_fun_id.neg, fun l hl z ↦ ?_⟩
      -- The functional equation at `-l` and `-z`; the multiplier is even in `l`, and the exponent
      -- is unchanged when `l` and `z` are both negated.
      have h_at : x.lagrangianTheta (-z + -l) =
          x.multiplier (-l) * cexp (x.automorphyForm (-l) (-z) + x.automorphyForm (-l) (-l) / 2) *
            x.lagrangianTheta (-z) :=
        h_eq (-l) (neg_mem hl) (-z)
      simp only [neg_add, h_at]
      simp [canonicalMultiplier]
    obtain ⟨ε, hε⟩ := x.exists_smul_lagrangianTheta_eq h_neg
    refine ⟨ε, fun z t ↦ ?_⟩
    -- Compute `x.thetaCoord (-t)` with the representative `-ratLift g t` of `-t`.
    have h_coord_neg : x.thetaCoord (-t) = normalizedShift x.automorphyForm
      (x.intAction D.rescaledBeta)
        (-x.torsionLift t) x.lagrangianTheta := by
      simpa [torsionLift, periodPoint] using
        x.thetaCoord_eq_normalizedShift (t := -t) (-ratLift g t) (by simp)
    have h_reflect : x.lagrangianTheta (-z + x.torsionLift t) =
        ε * x.lagrangianTheta (z + -x.torsionLift t) := by
      simpa [add_comm] using (congrFun hε (z + -x.torsionLift t)).symm
    rw [Units.val_neg, Units.val_one, neg_one_smul, neg_one_smul, h_coord_neg]
    -- With `a = x.torsionLift t`, both sides unfold to `χ(a)⁻¹ exp(-B(a, a) / 2 - B(a, -z))` times
    -- `θ(-z + a)` (the right side by `h_reflect`, `χ(-a) = χ(a)` and `B(-a, z) = B(a, -z)`).
    simp only [thetaCoord, normalizedShift, LinearMap.smul_apply, Pi.smul_apply, thetaShift_apply,
      smul_eq_mul, h_reflect]
    simp [canonicalMultiplier, field]

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.MultiplicativeNorm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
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

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.Filter _root_.FiniteDimensional

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {f : V → ℂ}
  {β c d : R} [IsFullRankLattice L]
  (h : IsHermitianAction L B F β) {v : Valuation ℂ ℝ≥0} [NeZero c] [NeZero d] {A : LatticeForm L}

include h

/-! ### Normalised translations, sizes and torsion points -/

variable [Module.Finite ℤ R]

/-! ### The theta identity and the kernel of a multiplication -/

/-- Let `d = star c`, let `μ` be the scalar of the theta identity `identity`, let `f` be a theta
function with the canonical multiplier and let `c g ∈ L`. Write `T(x, y)` for the value at `0` of
the normalised translate of `f` by `x` and then by `y`. Then `μ` times the value at `0` of the
normalised translate of `f` by `d q` equals `μ * T(d g, d q)` minus the sum over `z ∈ d⁻¹ L / L`
(with chosen representatives `z.out`) of `(B.riemannPhase (c g) (c z) - 1) * T(c z, c q)`. -/
lemma mul_normShift_eq_mul_normShift_sub_sum (hd : star c = d) {μ : ℂ}
    (identity : ∀ t ∈ B.thetaSpace h.multiplier,
      (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t)
    {f : V → ℂ} (hf : f ∈ B.thetaSpace h.multiplier) {g : V} (hg : F c g ∈ L) (q : V) :
    μ * h.normShift (F d q) f 0 =
      μ * h.normShift (F d q) (h.normShift (F d g) f) 0 -
        ∑ z : h.MulKernel d, (B.riemannPhase (F c g) (F c z.out) - 1) *
          h.normShift (F c q) (h.normShift (F c z.out) f) 0 := by
  have plain : ∑ z : h.MulKernel d, h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
      μ * h.normShift (F d q) f 0 := by
    simpa [h.normShift_comp_inverse_eq hd, mem_thetaSpace_iff_normalizedShift.mp hf]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) s 0) (identity f hf)
  have moved : ∑ z : h.MulKernel d, B.riemannPhase (F c g) (F c z.out) *
      h.normShift (F c q) (h.normShift (F c z.out) f) 0 =
        μ * h.normShift (F d q) (h.normShift (F d g) f) 0 := by
    simpa [h.normShift_comp_inverse_eq hd, h.normShift_comm (F c g),
      mem_thetaSpace_iff_normalizedShift.mp hf, hg]
      using congrArg (fun s : V → ℂ ↦ h.normShift (F d q) (h.normShift (F d g) s) 0) (identity f hf)
  simp [← plain, ← moved, sub_mul]

/-! ### The contraction argument -/

end New.ThetaTori.IsHermitianAction

/-! ## Good reduction of a theta torus over a good prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings

The moduli problem for a PEL datum `D : New.PEL E` is studied through one family `New.ThetaFamily`.
An object is rigid if it satisfies a constancy and spanning condition over Noetherian local rings.
Over a local Noetherian ring, rigidity yields a criterion for points in the kernel of the
polarisation to vanish. It also yields the identification of objects related by compatible
homomorphisms.

## Main definitions and results

* `New.ThetaFamily`: an abelian scheme with `𝓞 E`-action, theta coordinates and level points.
* `New.ThetaObject`: a point of the base; its abelian scheme, bundle and level points are
  pull-backs.
* `New.ThetaObject.FullLevelStructure`, `New.ThetaObject.FullLevelStructure.exists_pullback`:
  trivialisations of all torsion, and their pull-back along a local homomorphism to `ℂ`.
* `New.ThetaObject.HasSpanningCoords`: constant functions and spanning coordinates on every
  pull-back to a Noetherian local ring; such an object is called rigid.
* `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero`: a criterion, in characteristic
  `l`, for a point in the kernel of the polarisation to be zero.
* `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom`: for two objects with the same
  map `𝓞 E → B`, a homomorphism that respects the action, the pairing and the level points
  identifies them.

Notions from other files:
* `New.PEL.levelTorsion`: the level module: the O_E-submodule of (𝔸_f / Ô)^rank of elements killed
  by the level 𝔑.
* `New.Pic.pairing`: for c in Pic A and T-points x, y of A, the class
  ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T.
* `New.Variety.IsSectionLift`: a map H⁰(L) → H⁰(L') that is pull-back along f followed by some
  isomorphism f^*L ≅ L'; `New.Variety.IsTranslationLift` is the case of a translation, L' = L.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily`,
`Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and `Lib.Shimura.IntegralModel.UniversalFamily`
for sources.
-/

noncomputable section

/-! ## Theta objects of a family and their pull-backs along base morphisms -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.Matrix _root_.Matrix _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.Pic

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

/-! ### Objects and their data -/

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

attribute [local semireducible] _root_.GRHReadable.New.ThetaObject.groupScheme in
/-- The abelian scheme of an object is smooth of relative dimension
`New.Variety.abelianDim E D.Index`. -/
instance smoothOfRelativeDimension :
    SmoothOfRelativeDimension (abelianDim E D.Index) x.groupScheme.hom := by
  -- `simp` writes the structure map of the pull-back as `pullback.snd`, which has the instance
  simp [groupScheme]
  infer_instance

/-! ### Pull-backs of objects -/

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaNormality.RiemannRelation
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.ThetaTori.LatticeForm end GRHReadable.New.ThetaTori.LatticeForm
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Riemann's theta relation and the reduction of theta functions at a valuation

Theta functions `θ_s = x.thetaCoord s` (`s ∈ D.dualTorsion`) of a theta torus
`x : New.ThetaTori.ThetaTorus` and their reduction at a valuation `v` of `ℂ`.

* `New.ThetaTori.ThetaTorus.isCutOutAt_reduction`: under good reduction, the ideal of the reductions
  of all theta vectors `(θ_s z)_s` has the expected ranks and is cut out by the level points.
* `New.ThetaTori.ThetaTorus.riemann_relation`: Riemann's theta relation of degree `D.paddedNorm` in
  one variable.
* `New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le`: each `s` is `u + (s - u)`
  with theta constants of largest valuation.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`, `New.paddingTuple`: the systems of coefficients
  used in Riemann's relation.

Conventions: `x.torsionLift s` is a chosen lift of the torsion class `s`, `x.latticeOver S` the
lattice over a group `S` of classes, `x.intAction a` multiplication by `a ∈ 𝓞 E`, `x.multiplier` the
multiplier χ of the `θ_s`, and e(t) = exp(2πi t); `IsIntegralCoords w p` says that `p` are integral
homogeneous coordinates of a complex vector `w`, one of them a unit.

Notions from other files:
* `New.ThetaTori.ThetaTorus`: a polarised period map to `V`, with reflection matrix `ℓ`, such that
  multiplication by `star a` is adjoint to multiplication by `a ∈ 𝓞 E` for the form
  `x.automorphyForm`. In suitable coordinates `a` acts on `V` diagonally, through the complex
  embeddings of `E`.
* `New.ThetaTori.PeriodMap.thetaCoord`: The theta coordinate `θ_t`, `t ∈ T`: the normalised
  translate (`New.ThetaTori.normalizedShift`) of
  `New.ThetaTori.PeriodMap.exists_generator_thetaSpace` by the chosen lift `a_t` of `t`.
* `New.RealComplexForm.thetaShift` B a: the twisted translation f ↦ (z ↦ exp(−B(a,z) − B(a,a)/2)
  f(z + a)).
* `New.ThetaTori.LatticeForm.thetaNorm`: the supremum over torsion points x of the sizes
  `New.ThetaTori.LatticeForm.sizeAt` v(exp(−B(x,x)/2) f(x)). `New.ThetaTori.HasGoodReduction` asks,
  for an ample type on the lattice L, that this norm be multiplicative, that r > 1 and v(r) = 1, and
  that some N with v(N) = 1 multiply the dual lattice into L.

## Relation to the literature

Known result: Normal generation of sections on abelian varieties, kept under good reduction. Only
degrees that are powers of one integer r are treated, over a rank-one valuation ring of the complex
numbers, where powers of the sup-norm ball of theta functions are the balls and reduction keeps the
ranks. No cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. Here they are stated in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. They are proved by Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.
-/

noncomputable section

namespace New.ThetaTori.ThetaTorus

open _root_.Module _root_.Submodule _root_.GRHReadable.NNReal _root_.NNReal _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ThetaNull _root_.MvPolynomial _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.New.ThetaTori.LatticeForm _root_.GRHReadable.New.ThetaTori.PeriodMap

attribute [local instance low] Fintype.ofFinite

variable {V E k K : Type} [FinComplexSpace V]
  {v : Valuation ℂ ℝ≥0} [Field E] [CMBase E]
  {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
  (x : ThetaTorus D g ℓ V) [Fintype K]
  (a : K → 𝓞 E) {μ μ' : K → D.dualTorsion} {w : V} {t : D.dualTorsion} (p : K → 𝓞 E × 𝓞 E)

/-! ### Systems of coefficients -/

/-! ### Products of theta functions and Riemann's relation -/

/-- Translation by a rational point shifts the indices of a theta product. Let `y` be a rational
vector whose class `[y]` lies in `D.dualTorsion` (`hy`), let `u = x.periodPoint y` be its image in
`V`, and let `p` be a Riemann tuple (`hp`). Then the twisted translation by `u` for `r B` sends
`x.thetaProduct p μ w` to `χ(u)^r e(⟨β u, ∑ ā_k μ_k⟩)` times the product for `μ + a [y]`, where `χ`
is `x.multiplier`, `β = D.rescaledBeta ∈ 𝓞 E`, for which `β u` lies in
`x.latticeOver D.dualTorsion`, `p k = (a_k, b_k)`, `r = D.paddedNorm` and
`B = x.automorphyForm`. -/
lemma thetaShift_periodPoint_thetaProduct {y : D.Index → E}
    (hy : frameTorsionClass g y ∈ D.dualTorsion)
    {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D) (μ : K → D.dualTorsion) (z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift (x.periodPoint y) (x.thetaProduct p μ w) z =
      x.multiplier (x.periodPoint y) ^ D.paddedNorm *
        x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
          (x.torsionLift ↑(∑ k : K, star (p k).1 • μ k)) *
        x.thetaProduct p (μ + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • ⟨frameTorsionClass g y, hy⟩) ∘ p) w z := by
  -- Apply `thetaShift_thetaProduct` with `t = ∑ ā_k μ_k` itself (so `ht` is `rfl`) and the point
  -- `β u`, which lies in the lattice over `D.dualTorsion`.
  refine x.thetaShift_thetaProduct hp (t := ∑ k, star (p k).1 • μ k) rfl
    (x.intAction_rescaledBeta_mem_latticeOver le_rfl (x.mem_latticeOver.mpr hy)) (fun k ↦ ?_) z
  -- `a_k u` is the image of the rational vector `a_k • y`, whose class is `a_k [y]`; the theta law
  -- (`PeriodMap.thetaShift_thetaCoord`) for it gives the factor for `k`.
  have h_act : x.intAction (p k).1 (x.periodPoint y) = x.periodPoint ((p k).1 • y) := by
    simp [intAction, ← toRealVectors_smul]
  have h_class : frameTorsionClass g ((p k).1 • y) =
      (((p k).1 • ⟨frameTorsionClass g y, hy⟩ : D.dualTorsion) : AdelicTorsion E D.Index) :=
        map_smul ..
  rw [h_act]
  simpa [intAction, smul_comm (cmEmbedding (p k).1.val), add_comm, periodPoint, bicharacter] using
    x.thetaShift_thetaCoord h_class (μ k)

/-- Riemann's theta relation in one variable. Here x is a theta torus on V for the PEL datum `D`.
T = `D.dualTorsion` is the finite group of classes pairing trivially with all integral vectors, r =
`D.paddedNorm` ≥ 3, and T[r] = `D.rTorsion` is the r-torsion of T. For a tuple p = (a, b) with
values in 𝓞 E, `x.thetaProduct p μ w` is P(μ; z) = ∏_k θ_{μ_k}(a_k z + b_k w), where θ_s =
`x.thetaCoord s`.

Let p = (a, b) satisfy ∑ ā a = r, ∑ ā b = 0 (`hp`) and ∑ ā μ = t. Let q = (a', b') satisfy the same
with μ' in place of μ, and write P' for the product attached to q. Then |T| P'(μ'; 0) P(μ; z) = √[T
: T[r]] ∑_{s ∈ T} P(μ − a s; 0) P'(μ' + a' s; z), with both products taken at the same point w. -/
lemma riemann_relation {p : K → 𝓞 E × 𝓞 E} (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {q : K → 𝓞 E × 𝓞 E} (hq : IsRiemannTuple q D)
    (ht' : ∑ k : K, star (q k).1 • μ' k = t) [Fintype D.dualTorsion] (z : V) :
    Fintype.card D.dualTorsion * x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z =
      (D.rTorsion.relIndex D.dualTorsion).sqrt *
        ∑ s : D.dualTorsion,
          x.thetaProduct p (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ p) w 0 *
            x.thetaProduct q (μ' + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ q) w z := by
  -- Both products are theta functions of degree `r` for `x.latticeOver D.rTorsion`, whose dual
  -- lattice is `x.latticeOver D.dualTorsion`; apply Schur orthogonality over the lifts of
  -- `D.dualTorsion`.
  have hr : D.paddedNorm ≠ 0 := x.hasGoodReduction_one.one_lt.ne_bot
  have h_le : x.latticeOver D.rTorsion ≤ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian
  have h_dual : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion) =
    x.latticeOver D.dualTorsion := by
    rw [← x.dualLattice_periodLattice]
    refine le_antisymm (dualLattice_nsmul_le hr fun _ ↦ (x.nsmul_mem_latticeOver hr).mp) ?_
    intro u hu l hl
    -- `r • l` lies in `x.periodLattice`, which pairs integrally with `u`.
    simpa using hu _ ((x.nsmul_mem_latticeOver hr).mpr hl)
  have h_discrete : DiscreteTopology (x.latticeOver D.rTorsion) :=
    x.discreteTopology_latticeOver_lagrangian.of_subset h_le
  have h_theta {p : K → 𝓞 E × 𝓞 E} {μ : K → D.dualTorsion} (hp : IsRiemannTuple p D)
      (hμ : ∑ k, star (p k).1 • μ k = t) :
      x.thetaProduct p μ w ∈
        (D.paddedNorm • x.automorphyForm).thetaSpace (L := x.latticeOver D.rTorsion) fun l ↦
          (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) := by
    have h_diff (s : D.dualTorsion) : Differentiable ℂ (x.thetaCoord s) :=
      (x.thetaCoord_mem_thetaSpace s).1
    refine ⟨by fun_prop [thetaProduct], fun l hl z ↦ ?_⟩
    -- Each factor is a theta function for `x.latticeOver D.lagrangian`, which contains the
    -- multiples of `l`.
    have h_mem (k : K) : x.intAction (p k).1 l ∈ x.latticeOver D.lagrangian := h_le <| by
      grind [=_ nsmul_mem_latticeOver, PEL.rTorsion, intAction_mem_periodLattice, =_ map_nsmul]
    simp only [Pi.pow_apply]
    rw [mul_right_comm,
      ← x.thetaShift_thetaProduct hp hμ (x.latticeOver_mono D.lagrangian_le_dualTorsion (h_le hl))
        fun k ↦
      thetaShift_of_mem (x.thetaCoord_mem_thetaSpace_lagrangian _) (h_mem k)]
    simp [field, thetaShift_apply, exp_add, exp_neg]
  let pt (s : D.dualTorsion) : (D.paddedNorm • x.automorphyForm).dualLattice
    (L := x.latticeOver D.rTorsion) :=
    ⟨x.torsionLift s, h_dual.ge (x.torsionLift_mem_latticeOver s)⟩
  -- Adding `u` permutes the lifts `pt s` modulo `x.latticeOver D.rTorsion`: `u` is the image of a
  -- rational vector `y`, and `s` goes to the class of `y` plus `s`.
  have h_perm (u : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion)) :
      ∃ e : D.dualTorsion ≃ D.dualTorsion, ∀ s : D.dualTorsion,
        ↑(u + pt s - pt (e s)) ∈ x.latticeOver D.rTorsion := by
    obtain ⟨y, hy, hyu⟩ : ∃ y : D.Index → E,
      frameTorsionClass g y ∈ D.dualTorsion ∧ x.periodPoint y = u :=
      h_dual.le u.property
    use .addLeft ⟨_, hy⟩
    have h_class_zero (a : AdelicTorsion E D.Index) :
        frameTorsionClass g (y + ratLift g a - ratLift g (frameTorsionClass g y + a)) = 0 := by simp
    simp [pt, ← hyu, ← map_add, ← map_sub, torsionLift, h_class_zero]
  -- The Appell–Humbert datum of degree `r` for which both products are theta functions.
  have h_datum : IsAppellHumbert (L := x.latticeOver D.rTorsion) (D.paddedNorm • x.automorphyForm)
      fun l ↦ (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) :=
    ((x.isAppellHumbert_of_le h_le).nsmul _).mul_riemannPhase (x.torsionLift t) x.automorphyForm
  -- Schur orthogonality for the translates by the lifts `pt s`.
  have h_appell :
      ((D.rTorsion.relIndex D.dualTorsion).sqrt : ℂ) *
          ∑ s : D.dualTorsion, (D.paddedNorm • x.automorphyForm).thetaShift (-(pt s : V))
            (x.thetaProduct p μ w) 0 *
            (D.paddedNorm • x.automorphyForm).thetaShift (pt s) (x.thetaProduct q μ' w) z =
        Fintype.card D.dualTorsion * x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z := by
    rw [← x.relIndex_latticeOver, ← h_dual]
    exact h_datum.sum_shift_mul_shift (hp := x.isPosRiemann.nsmul hr) D.dualTorsion pt h_perm
      ⟨_, h_theta hq ht'⟩ ⟨_, h_theta hp ht⟩ 0 z
  rw [← h_appell]
  congr with s
  -- The factors for `-s` and `s` cancel: the multiplier at the lift of `s`, written as an
  -- exponential, has `2 r`-th power `1` (`PeriodMap.riemannPhase_rescaledBeta_eq`).
  have h_phase : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.torsionLift s))
        (x.periodPoint (ratLift g s)) =
      x.automorphyForm.riemannPhase (x.periodPoint (ratLift g s))
        ((Nat.card D.dualTorsion / 2) • x.torsionLift s) :=
    x.riemannPhase_rescaledBeta_eq (x.torsionLift_mem_latticeOver s)
      (x.torsionLift_mem_latticeOver s) rfl
  have h_multiplier_sq :
      (cexp (Real.pi * I *
        (x.automorphyForm.riemannForm (x.intAction D.rescaledBeta
          (x.realEquiv (toRealVectors (ratLift g s))))
          (x.realEquiv (toRealVectors (ratLift g s))) : ℂ)) ^ D.paddedNorm) ^ 2 = 1 := by
    simpa [two_mul, add_mul, sq, torsionLift, periodPoint, canonicalMultiplier, exp_add, mul_pow]
      using congrArg (fun c : ℂ ↦ c ^ D.paddedNorm) h_phase
  have h_neg : -x.torsionLift s = x.periodPoint (-ratLift g s) := by simp [torsionLift, periodPoint]
  have h_neg_s : (⟨-s.val, neg_mem s.property⟩ : D.dualTorsion) = -s := rfl
  change (D.paddedNorm • x.automorphyForm).thetaShift (-x.torsionLift s) (x.thetaProduct p μ w) 0 *
      (D.paddedNorm • x.automorphyForm).thetaShift (x.torsionLift s) (x.thetaProduct q μ' w) z = _
  -- Translation by `∓` the lift of `s` shifts the indices (`thetaShift_periodPoint_thetaProduct`).
  rw [h_neg, torsionLift, x.thetaShift_periodPoint_thetaProduct (y := -ratLift g s) (by simp) hp,
    x.thetaShift_periodPoint_thetaProduct (y := ratLift g s) (by simp) hq]
  simp [ht, ht', field, sub_eq_add_neg, ← smul_neg, periodPoint, canonicalMultiplier, exp_neg,
    thetaProduct, h_neg_s, h_multiplier_sq]

/-- Let `θ_o(0)` have the largest valuation among the theta constants `θ_t(0)` (`ho`), and let that
valuation be at most those of `θ_{s-u}(0)` and `θ_{-u}(0)` (`h_best`). Then each of `θ_u(0)`,
`θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation. -/
lemma valuation_thetaCoord_le_of_le_inf {s u o : D.dualTorsion}
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (h_best : v (x.thetaCoord o 0) ≤ v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) :
    ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- The symmetry `PeriodMap.exists_thetaCoord_sign_smul`, used twice at `0`, carries the bound
  -- from `-u` to `u`.
  obtain ⟨η, hη⟩ := x.exists_thetaCoord_sign_smul (-1)
  have h_symm (t : D.dualTorsion) : x.thetaCoord t 0 = η * x.thetaCoord (-t) 0 := by
    simpa using hη 0 t
  -- For `-u` and `s - u` the bound is `h_best` with `ho`.
  have h_rest : ∀ i ∈ [-u, s - u], ∀ t : D.dualTorsion,
    v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
    grind
  refine List.forall_mem_cons.mpr ⟨fun t ↦ ?_, h_rest⟩
  calc v (x.thetaCoord t 0) = v η * v (x.thetaCoord (-t) 0) := by rw [h_symm, map_mul]
    _ ≤ v η * v (x.thetaCoord (-u) 0) := by grw [ho (-t), h_best.trans inf_le_right]
    _ = v (x.thetaCoord u 0) := by rw [h_symm u, map_mul]

/-- The bound on the values of the size function in the proof of
`exists_forall_valuation_thetaCoord_zero_le`. Let `r = D.paddedNorm = k + 3` and `v |T| = 1` (`hv`),
let `θ_o(0) ≠ 0` have the largest valuation `top` among the theta constants (`ho`), and let `u`
maximise `min (v θ_{s-t}(0)) (v θ_{-t}(0))` over `t`, with maximum `best` (`hu`). If every
`v θ_t(z)` is at most `v (exp (B(z, z) / 2)) ρ` (`h_le`), `ρ` the norm of `θ_0`, then at each
torsion point `z` the product of the sizes (`New.ThetaTori.LatticeForm.sizeAt`) of `θ_s`,
`θ_{r o - s}` and `θ_0 ^ (k + 1)`, times `top`, is at most `best ρ ^ r`. The proof applies Riemann's
relation and the ultrametric inequality. Here `T = D.dualTorsion` and `B = x.automorphyForm`. -/
lemma mul_sizeAt_le_inf_mul_thetaNorm_pow [Fintype D.dualTorsion] {s o u : D.dualTorsion}
    {k : ℕ} (hr_eq : D.paddedNorm = 2 + k + 1) (hv : v (Fintype.card D.dualTorsion) = 1)
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (hu : ∀ t : D.dualTorsion, v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0) ≤
      v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0))
    (h_top : x.thetaCoord o 0 ≠ 0)
    (h_le : ∀ (t : D.dualTorsion) (z : torsionPoints x.periodLattice),
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * x.automorphyForm.thetaNorm v
        (x.thetaCoord 0))
    (z : torsionPoints x.periodLattice) :
    v (x.thetaCoord o 0) *
        (x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
          (x.thetaCoord (D.paddedNorm • o - s)) *
          ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))) z ≤
      (v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) *
        x.automorphyForm.thetaNorm v (x.thetaCoord 0) ^ D.paddedNorm := by
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  let κ : Type := Option (Fin 2 ⊕ Fin k)
  let μ : κ → D.dualTorsion := fun i ↦ i.elim (D.paddedNorm • o - s) (Sum.elim ![s, 0] 0)
  let oneZero : κ → 𝓞 E × 𝓞 E := const κ (1, 0)
  have h_one : IsRiemannTuple oneZero D := by simp [IsRiemannTuple, oneZero, κ, hr_eq]
  -- `|T| θ_o(0) ^ r P(μ; z) = √index ∑ t, P(μ - t; 0) θ_{o + t}(z) ^ r`, where `P(μ; ·)` is the
  -- product of the `θ_{μ i}`.
  have h_sum : ∑ i : κ, star (oneZero i).1 • μ i = ∑ i : κ, star (oneZero i).1 • const κ o i := by
    simp [oneZero, κ, μ, hr_eq]
  let term (t : D.dualTorsion) : ℂ :=
    x.thetaProduct oneZero (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • t) ∘ oneZero) 0 0 *
      x.thetaProduct oneZero (const κ o + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • t) ∘ oneZero) 0 z
  have h_rel :
      (Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0 *
          x.thetaProduct oneZero μ 0 z = (D.rTorsion.relIndex D.dualTorsion).sqrt * ∑ t :
            D.dualTorsion, term t :=
    x.riemann_relation (w := 0) h_one h_sum h_one rfl z
  have h_bound :
      v (card D.dualTorsion * x.thetaProduct oneZero (const κ o) 0 0 * x.thetaProduct oneZero μ 0 z)
        ≤
        best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^ D.paddedNorm := by
    -- Bound each term on the right of `h_rel` (ultrametric inequality): one constant is at most
    -- `best`, the others at most `top`. `v.leSubmodule c` is the set of `y` with `v y ≤ c`.
    rw [h_rel]
    suffices h_terms : ∑ t : D.dualTorsion, term t ∈
          v.leSubmodule (best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^
            D.paddedNorm) from
      (v.leSubmodule _).smul_mem (Nat.cast (D.rTorsion.relIndex D.dualTorsion).sqrt) h_terms
    refine sum_mem fun t _ ↦ ?_
    have h_pair : v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) ≤ best * top := by
      grw [← min_mul_max, hu t, max_le (ho (s - t)) (ho (-t))]
    calc v _ = v (x.thetaCoord (D.paddedNorm • o - s - t) 0) *
          (v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) * v (x.thetaCoord (-t) 0) ^ k) *
          v (x.thetaCoord (o + t) z) ^ D.paddedNorm := by
            simp [term, oneZero, κ, μ, hr_eq, thetaProduct]
      _ ≤ top * (best * top * top ^ k) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^
        D.paddedNorm := by
        grw [h_pair, ho (D.paddedNorm • o - s - t), ho (-t), h_le]
      _ = _ := by ring
  -- Compare `h_bound` with the goal: with `e = v (exp (B(z, z) / 2))`, the product for `μ` has
  -- valuation `φ z * e ^ r`, and the constant factor has valuation `top ^ r`.
  have h_φ : φ z * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm = v
    (x.thetaProduct oneZero μ 0 z) := by
    simp only [φ, Pi.mul_apply, sizeAt_pow, Pi.pow_apply]
    simp [sizeAt, thetaProduct, oneZero, κ, μ, hr_eq, thetaShift_apply, exp_neg, field, pow_add,
      mul_pow]
  have h_const :
      v ((Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0) = top ^
        D.paddedNorm := by
    simp [thetaProduct, oneZero, κ, hv, hr_eq, top]
  have h_e_pos : 0 < v (exp (x.automorphyForm z z / 2)) := by simp [Valuation.pos_iff, exp_ne_zero]
  have h_top_pos : 0 < top := by simpa [top, Valuation.pos_iff] using h_top
  refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos h_top_pos (k + 2))
    (pow_pos h_e_pos D.paddedNorm))
  calc top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm * (top * φ z)
      = v ((Fintype.card D.dualTorsion : ℂ) * x.thetaProduct oneZero (const κ o) 0 0 *
          x.thetaProduct oneZero μ 0 z) := by
        rw [map_mul, h_const, ← h_φ, hr_eq]
        ring
    _ ≤ best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^ D.paddedNorm := h_bound
    _ = top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm *
      (best * ρ ^ D.paddedNorm) := by ring

/-- Under good reduction at `v` (`h_good`, see `New.ThetaTori.HasGoodReduction`) and
`v |T| = 1` (`hv`), for every `s` in `T = D.dualTorsion` there is `u` such that each of the theta
constants `θ_u(0)`, `θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation among all `θ_t(0)`. So `s`
is both a sum `u + (s - u)` and a difference `(s - u) - (-u)` of such indices. -/
lemma exists_forall_valuation_thetaCoord_zero_le (h_good : HasGoodReduction x.automorphyForm
  x.multiplier v D.paddedNorm) (hv : v (Nat.card D.dualTorsion) = 1)
    (s : D.dualTorsion) :
    ∃ u : D.dualTorsion, ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion,
      v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- Let `top` be the largest of the `v (θ_t 0)`, taken at `o`, and `best` the largest of the minima
  -- of `v (θ_{s - t} 0)` and `v (θ_{-t} 0)`, taken at `u`. Riemann's relation for
  -- `θ_{r o - s} θ_s θ_0 ^ (r - 2)` and `θ_o ^ r`, with the multiplicative norm, gives
  -- `top ≤ best`. Here `r = D.paddedNorm`.
  cases nonempty_fintype D.dualTorsion
  obtain ⟨k, hr_eq⟩ : ∃ k : ℕ, D.paddedNorm = 2 + k + 1 :=
    Nat.exists_eq_add_of_lt D.three_le_paddedNorm
  obtain ⟨o, ho⟩ := exists_max fun t : D.dualTorsion ↦ v (x.thetaCoord t 0)
  obtain ⟨u, hu⟩ := exists_max fun t : D.dualTorsion ↦
    v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0)
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  suffices h_best : top ≤ best from ⟨u, x.valuation_thetaCoord_le_of_le_inf ho h_best⟩
  -- All `x.thetaCoord t` have the same norm `ρ > 0`, and they do not all vanish at `0`.
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  have hρ : 0 < ρ := h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace 0) (x.thetaCoord_ne_zero 0)
  have h_top : x.thetaCoord o 0 ≠ 0 := fun h_zero ↦ x.thetaCoord_vector_ne_zero 0 <|
    funext fun t ↦ by simpa [top, h_zero] using ho t
  have h_size_mem (t : D.dualTorsion) : x.automorphyForm.sizeAt v (x.thetaCoord t) ∈
    x.automorphyForm.sizes v :=
    .of_mem_thetaSpace h_good.toIsAmpleType (x.thetaCoord_mem_thetaSpace t)
  have h_le (t : D.dualTorsion) (z : torsionPoints x.periodLattice) :
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * ρ := by
    simpa [sizeAt, field, thetaNorm_thetaCoord, thetaShift_apply, exp_neg, Valuation.pos_iff] using
      le_iSup_of_mem_sizes (h_size_mem t) z
  -- The norm is multiplicative, so the size `φ` of the product has norm `ρ ^ r`.
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  have h_sz_mul : x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) ∈
      (x.automorphyForm + x.automorphyForm).sizes v := by
    simpa [Pi.mul_def] using mul_shift_mem_sizes (h_size_mem s) (h_size_mem (D.paddedNorm • o - s))
      0
  have h_norm : iSup φ = ρ ^ D.paddedNorm := by
    rw [h_good.hasMultiplicativeNorm h_sz_mul
        (.of_mem_thetaSpace (h_good.nsmul k.succ_ne_zero) (pow (x.thetaCoord_mem_thetaSpace 0) _)),
      h_good.hasMultiplicativeNorm (h_size_mem _) (h_size_mem _)]
    grind [thetaNorm_pow, thetaNorm_thetaCoord]
  -- It suffices to bound the values of `φ`: take the supremum and cancel `ρ ^ r`.
  suffices h_value : ∀ z : torsionPoints x.periodLattice, top * φ z ≤ best * ρ ^ D.paddedNorm by
    have h_sup : top * ρ ^ D.paddedNorm ≤ best * ρ ^ D.paddedNorm := by
      simpa [h_norm] using mul_iSup_le h_value
    exact le_of_mul_le_mul_right h_sup (pow_pos hρ D.paddedNorm)
  exact x.mul_sizeAt_le_inf_mul_thetaNorm_pow hr_eq (by simpa using hv) ho hu h_top h_le

/-- Under good reduction, the forms of degree `r ^ j` in the theta coordinates with integral
coefficients give exactly the norm ball of `θ_c ^ (r ^ j)`: the theta functions of `r ^ j • B` with
norm at most that of `θ_c ^ (r ^ j)` (`h_good.pow j` is good reduction for `r ^ j • B`). Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
lemma range_aeval_thetaCoord_eq_normBall
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    ((aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
      (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) := by
  rw [LinearMap.range_domRestrict, map_homogeneousSubmodule_eq_formSpan,
    x.formSpan_eq_normBall v h_good]

/-- Smallness is read off from reductions at points that represent the dual lattice. Let `x` have
good reduction at `v` (`h_good`) and let `φ` map the valuation ring of `v` onto a field `k`. Let the
points `a b` represent the dual lattice of `r ^ j • B` modulo `x.periodLattice` (`ha`), and let
`p b` be integral coordinates of the theta vector at `a b` (`hp`). Then a form `f` of degree
`r ^ j` is small at `c` iff its reduction by `φ` vanishes at every point `φ ∘ p b`. Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
lemma isSmallForm_iff_forall_eval_map_eq_zero [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Surjective φ) (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) {I : Type} {a : I → V} {p : I → D.dualTorsion → v.valuationSubring}
    (ha : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ b : I,
      a b - u ∈ x.periodLattice)
    (hp : ∀ b : I, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (a b)) (p b))
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ b : I, (f.val.map φ).eval (φ ∘ p b) = 0 := by
  let ev : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)
    →ₗ[v.valuationSubring] V → ℂ :=
    (aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))
  have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by
    simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
  -- By homogeneity the values of the forms at `p b` are integral coordinates of their values at
  -- `a b`; the power of a unit coordinate is a unit.
  have h_aff (b : I) : IsIntegralCoords (fun g ↦ ev g (a b)) fun g ↦ g.val.eval (p b) := by
    obtain ⟨s, hs_eq, i, hi_unit⟩ : ∃ s : ℂ,
      (∀ t : D.dualTorsion, (p b t : ℂ) = x.thetaCoord t (a b) / s) ∧
        ∃ i : D.dualTorsion, v (p b i) = 1 := hp b
    refine ⟨s ^ D.paddedNorm ^ j, fun g ↦ ?_, ⟨_, isHomogeneous_X_pow i _⟩, by simp [hi_unit]⟩
    simpa [ev, eval_eq, aeval_def, eval₂_eq, hs_eq, div_eq_inv_mul] using
      eval₂_mul_of_isHomogeneous g.property (algebraMap ..) s⁻¹ _
  have h_ball : ev.range = (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
    x.range_aeval_thetaCoord_eq_normBall h_good c j
  show (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (ev f) < x.automorphyForm.thetaNorm v
    (x.thetaCoord c) ^ D.paddedNorm ^ j ↔ _
  simpa [thetaNorm_pow, ← h_max, map_eval] using
    (h_good.pow j).thetaNorm_lt_iff_coords (pow (x.thetaCoord_mem_thetaSpace c) _)
      (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball ha h_aff f

/-- Smallness is read off at the points of the chart `c`. Under good reduction (`h_good`), with
`φ` onto a field and `q z` integral coordinates of the theta vector at every `z ∈ V` (`hq`), a
form `f` of degree `r ^ j` is small at `c` iff its reduction vanishes at each point `φ ∘ q z`
whose coordinate `c` is nonzero. Here `r = D.paddedNorm`. -/
lemma isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero [Field k]
    {φ : v.valuationSubring →+* k} (hφ : Surjective φ)
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
      (c : D.dualTorsion) (j : ℕ)
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ z : V, φ (q z c) ≠ 0 → (f.val.map φ).eval (φ ∘ q z) = 0 := by
  -- Multiplying `f` by `X c ^ e` to reach degree `r ^ (j + 1)` multiplies norm and radius by the
  -- same factor. In that degree all points of `V` may be used, and `X c ^ e` vanishes exactly
  -- where the coordinate `c` does.
  obtain ⟨e, he_pos, h_deg⟩ : ∃ e > 0, D.paddedNorm ^ (j + 1) = D.paddedNorm ^ j + e :=
    lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) h_good.one_lt)
  have hρ : 0 < x.automorphyForm.thetaNorm v (x.thetaCoord c) :=
    h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace c) (x.thetaCoord_ne_zero c)
  have h_hom : IsHomogeneous (f.val * X c ^ e) (D.paddedNorm ^ (j + 1)) := by
    simpa [h_deg] using f.property.mul (isHomogeneous_X_pow c e)
  let f' : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ (j + 1)) :=
    ⟨f.val * X c ^ e, h_hom⟩
  have h_mul : (D.paddedNorm ^ (j + 1) • x.automorphyForm).thetaNorm v
    (aeval x.thetaCoord (f.val * X c ^ e)) =
      (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) *
        x.automorphyForm.thetaNorm v (x.thetaCoord c) ^ e := by
    have h_mem_ball : aeval x.thetaCoord f.val ∈
        (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
      (x.range_aeval_thetaCoord_eq_normBall h_good c j).le ⟨f, rfl⟩
    rw [map_mul, map_pow, aeval_X, h_deg, add_smul, ← thetaNorm_pow, LatticeForm.thetaNorm,
      sizeAt_mul]
    exact h_good.hasMultiplicativeNorm
      (.of_mem_thetaSpace (h_good.pow j).toIsAmpleType (Submodule.mem_inf.mp h_mem_ball).left)
      (.of_mem_thetaSpace (h_good.nsmul he_pos.ne') (pow (x.thetaCoord_mem_thetaSpace c) e))
  have h_small : x.IsSmallForm c (j + 1) f' ↔ x.IsSmallForm c j f := by
    simp_rw [IsSmallForm, f', h_mul, h_deg, pow_add, mul_lt_mul_iff_left₀ (pow_pos hρ e)]
  rw [← h_small, x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c (j + 1)
    (fun u ↦ ⟨(u : V), by simp⟩) hq f']
  simp [f', he_pos.ne', or_iff_not_imp_right]

/-- Under good reduction at `v` (`h_good`), with `φ` onto a field `k`, `q z` integral coordinates of
the theta vector `(θ_s(z))_s` at every `z ∈ V` and `p l` those at the lift of each level point `l`:
if each `N l` has the coordinates `φ ∘ p l` at `t`, then `N` cuts out at `t` the reduced vectors
`φ ∘ q z` (`New.Variety.ThetaNull.IsCutOutAt`). That is: in all charts of the `N l` at `t` and each
chart `c`, the ideal of those vectors with `c`-coordinate ≠ 0, scaled to 1, satisfies
`IsCutOut D.paddedNorm D.exponentBound` with ranks `thetaRanks D.dualTorsion D.paddedNorm` (the
dimensions of the theta spaces of `r ^ j • x.automorphyForm`; for `j ≤ D.exponentBound` the level
points `D.levelTorsion` represent its dual lattice mod `x.periodLattice`) for the affine coordinates
of the `N l` at `t`. Here `r = D.paddedNorm`. -/
lemma isCutOutAt_reduction [Field k] {φ : v.valuationSubring →+* k} (hφ : Surjective φ)
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    {q : V → D.dualTorsion → v.valuationSubring}
      {p : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hq_coords : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
    (hp_coords : ∀ l : D.levelTorsion,
      IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (x.torsionLift l)) (p l))
    {S : AlgebraicGeometry.Scheme} {t : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S}
    {N : D.levelTorsion → LineBundle S D.dualTorsion}
    (hN_coords : ∀ l : ↥D.levelTorsion, (N l).IsHomogeneousCoords t fun s : D.dualTorsion ↦
      φ (p l s)) :
    IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) N t
      (Set.range fun z : V ↦ φ ∘ q z) := by
  -- In the chart `c` the forms of degree `r ^ j` vanishing at the reduced points are the small
  -- ones, so the ranks are those of the reduced norm balls and may be read at the level points.
  intro chart h_chart c
  have h_dual (j : ℕ) :
      (D.paddedNorm ^ j • x.automorphyForm).dualLattice = x.latticeOver
        (D.dualTorsion.comap (nsmulAddMonoidHom (D.paddedNorm ^ j))) := by
    ext u
    rw [mem_dualLattice_nsmul, x.dualLattice_periodLattice,
      x.nsmul_mem_latticeOver (pow_ne_zero j h_good.one_lt.ne_bot)]
  -- `J` is the ideal of the reduced points in the chart `c`.
  let J : Ideal (MvPolynomial D.dualTorsion k) :=
    ⨅ pt ∈ {pt ∈ Set.range (fun z : V ↦ φ ∘ q z) | pt c ≠ 0},
      RingHom.ker (MvPolynomial.eval fun s : D.dualTorsion ↦ pt s / pt c)
  have h_ideal (j : ℕ) (f : homogeneousSubmodule D.dualTorsion v.valuationSubring
    (D.paddedNorm ^ j)) :
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f := by
    simp +contextual [J, x.isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero hφ h_good hq_coords,
      eval₂_mul_of_isHomogeneous f.property, div_eq_inv_mul]
  have h_lift (d : ℕ) : Surjective fun f : homogeneousSubmodule D.dualTorsion v.valuationSubring d ↦
      (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule D.dualTorsion k d) :=
    surjective_map_homogeneous hφ d
  refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · -- The rank is the dimension of the theta space, whose square is an index of lattices.
    let red : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j) →ₛₗ[φ]
      MvPolynomial D.dualTorsion k ⧸ J :=
      { toFun f := Ideal.Quotient.mk J (f.val.map φ)
        map_add' := by simp
        map_smul' c f := by
          have h_alg :
              algebraMap k (MvPolynomial D.dualTorsion k ⧸ J) (φ c) = Ideal.Quotient.mk J
                (C (φ c)) := rfl
          simp [Algebra.smul_def, h_alg] }
    have h_range : imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j)) = span k
      (Set.range red) := by
      rw [← (imageMod ..).span_eq, map_coe, Set.image_eq_range, ← (h_lift _).range_comp]
      rfl
    have h_zero (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
        red f = 0 ↔ (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) <
          (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v
            (x.thetaCoord c ^ D.paddedNorm ^ j) := by
      rw [thetaNorm_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.trans (h_ideal j f)

    -- The rank is the dimension of the theta space of degree `r ^ j` ...
    have h_ball : ((aeval x.thetaCoord).toLinearMap.domRestrict
          (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
        (h_good.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) :=
      x.range_aeval_thetaCoord_eq_normBall h_good c j
    change finrank k (imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j))) =
      thetaRanks D.dualTorsion D.paddedNorm j
    rw [h_range, (h_good.pow j).finrank_reduction_eq (pow (x.thetaCoord_mem_thetaSpace c) _)
      (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball hφ h_zero]
    -- ... whose square is the index of `x.periodLattice` in the dual lattice.
    rw [← Nat.sqrt_eq' (finrank ..),
      (h_good.pow j).finrank_thetaSpace_sq (hp := (h_good.pow j).isPosRiemann), h_dual,
      x.relIndex_latticeOver]
    simp [thetaRanks]
  · -- For `j ≤ D.exponentBound` the level points represent the dual lattice in degree `r ^ j`
    -- modulo `x.periodLattice`: its classes are killed by the level (`D.mem_torsionBy_level`).
    have h_repr : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ l : D.levelTorsion,
        x.torsionLift l - u ∈ x.periodLattice := by
      rw [h_dual]
      rintro ⟨_, y, hy_class, rfl⟩
      use ⟨_, D.mem_torsionBy_level _ hj _ hy_class⟩
      simp [torsionLift, sub_mem_periodLattice_iff]
    intro f₀ hf₀
    -- `f₀` is the reduction of a form `f` over the valuation ring.
    obtain ⟨f, hf⟩ := h_lift (D.paddedNorm ^ j) ⟨f₀, hf₀⟩
    obtain rfl : f.val.map φ = f₀ := congrArg Subtype.val hf
    refine (h_ideal j f).trans
      ((x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c j h_repr hp_coords f).trans ?_)
    -- The coordinates at `t` are those of `φ ∘ p b` divided by a nonzero one, the coordinate of the
    -- chart `chart b`.
    have h_unit (b : D.levelTorsion) : φ (p b (chart b)) ≠ 0 :=
      ((hN_coords b (chart b)).left.mp (h_chart b)).ne_zero
    simp [hN_coords _ _, h_unit, eval₂_mul_of_isHomogeneous f.property, comp_def, mul_comm (φ _)]

end New.ThetaTori.ThetaTorus

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.LieExponential
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsAbelianSchemeObjOverSchemePullback _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponential of compact commutative Lie groups and uniformisation of abelian varieties

The complex points `New.ComplexPoint A` of a scheme `A` over ℂ carry the classical topology. Here
`A` is an object of `Over (Spec ℂ)`, and a point is a morphism from `Spec ℂ` over it. A smooth
scheme has holomorphic charts, and a projective variety has compact complex points. For an abelian
variety A with a projective embedding (`New.LineBundle.IsProjEmbedding`), the group A(ℂ) is
therefore compact and commutative with a holomorphic chart at 0. An exponential map exists for any
such group, and it gives a uniformisation of A by ℂᵈ, where d is the dimension of A.

## Main definitions and results

* `New.exists_lie_exponential` constructs the exponential map of a compact commutative group with a
  chart at `0` in which addition is complex analytic. The value at `v` is a limit of `n • ψ (v / n)`
  along an ultrafilter on `ℕ`, which exists by compactness; no differential equation is solved.
* `New.exists_holomorphic_chart`: a smooth scheme has a holomorphic chart at every complex point.
* `New.LineBundle.IsProjEmbedding.compactSpace_complexPoint`: the complex points of a projective
  variety are compact.
* `New.LineBundle.IsProjEmbedding.nonempty_uniformisation`: an abelian variety of dimension d is
  uniformised by ℂᵈ.

Notions from other files:
* `New.IsFullRankLattice L`: the `ℤ`-submodule `L` of `V` is discrete and spans `V` over `ℝ`. Here
  `V` is a `FinComplexSpace`, that is, a finite-dimensional complex normed space.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.Uniformisation`: a surjective homomorphism from a complex vector space V to the complex
  points of A, with kernel a lattice, holomorphic and immersive, through which homomorphisms
  holomorphic at 0 factor ℂ-linearly.
* `New.LineBundle.IsProjEmbedding`: The linear system N embeds the proper scheme X in projective
  space: points in one chart with the same affine coordinates and the same base point are equal.
* `New.HasGermAt`: For each open U of X containing φ(w₀) and each f regular on U: φ(w) lies in U for
  w near w₀, and the function f∘φ satisfies Q. `New.HolomorphicAt` is the case where Q is
  analyticity at w₀.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

/-! ## The exponential map of a compact commutative complex Lie group -/

/-! ## Classical topology, charts, compactness and uniformisation -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Topology _root_.GRHReadable.New.PointFn _root_.GRHReadable.New.ProjSpace _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.GRHReadable.Function _root_.Function _root_.AnalyticAt _root_.TopologicalSpace _root_.ContinuousLinearMap.HasRightInverse _root_.ContinuousLinearEquiv _root_.MvPolynomial

attribute [local instance low] Fintype.ofFinite

variable {A : Over (Spec (CommRingCat.of ℂ))} {T : Type*} {ι : Type} {d : ℕ}
  {t₀ : T} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N : LineBundle A.left ι}

/-- A scheme smooth of relative dimension `d` over ℂ has a holomorphic chart at every complex point
`x`: maps `φ` to ℂᵈ and `ψ` back with `φ x = 0`, such that `ψ` inverts `φ` near `x` and near `0`,
`φ` is continuous near `x`, `ψ` is a holomorphic family at `0`, and along every holomorphic family
`γ` through `x` the map `φ ∘ γ` is analytic, with derivative zero in each direction in which `γ`
is constant to first order. -/
lemma exists_holomorphic_chart (hd : SmoothOfRelativeDimension d A.hom) (x : ComplexPoint A) :
    ∃ᵉ (φ : ComplexPoint A → Fin d → ℂ) (ψ : (Fin d → ℂ) → ComplexPoint A),
      φ x = 0 ∧
      -- (a) `ψ` is a left inverse of `φ` near `x`, where `φ` is continuous
      (∀ᶠ y : ComplexPoint A in 𝓝 x, ψ (φ y) = y ∧ ContinuousAt φ y) ∧
      -- (b) `ψ` is a right inverse of `φ` near `0`
      φ ∘ ψ =ᶠ[𝓝 0] id ∧
      -- (c) `ψ` is a holomorphic family of points
      HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0 ∧
      -- (d) `φ` takes holomorphic families through `x` to analytic maps, and a zero
      -- tangent vector of the family to a zero derivative
      ∀ {P : Type} [FinComplexSpace P] {γ : P → ComplexPoint A} {w : P}, γ w = x →
        HolomorphicAt (fun z : P ↦ (γ z).1) w →
        AnalyticAt ℂ (φ ∘ γ) w ∧
        ∀ v : P, IsFirstOrderConst (fun z : P ↦ (γ z).1) w v → fderiv ℂ (φ ∘ γ) w v = 0 := by
  classical
  -- Near x the scheme is cut out of affine space ℂ^ι by equations F with onto derivative. The
  -- chart of the scheme is the chart c of the zeros of F (`exists_zero_set_chart`), applied to
  -- the coordinates of a point.
  -- `P` is a submersive presentation of Γ(A, U) over Γ(Spec ℂ, V), for affine opens U ∋ x and V,
  -- with variables ι, relations σ and #ι - #σ = d; the two `_` are the finiteness instances.
  obtain ⟨V, hV, U, hU, hxU, e, ι, σ, _, _, P, (h_dim : Nat.card ι - Nat.card σ = d)⟩ :=
    hd.exists_isStandardSmoothOfRelativeDimension (x.left (closedPoint ℂ))
  have h_nonempty : Nonempty (ComplexPoint A) := ⟨x⟩
  have hx : LandsIn x.left U := landsIn_iff_mem.mpr hxU
  have hV1 : LandsIn (𝟙 _) V := by simpa using hx.mono e
  algebraize [(A.hom.appLE V U e).hom]
  -- `E q` is the polynomial function on ℂ^ι of `q`; `a y` are the coordinates of a point `y` of
  -- `U`.
  let E (q : P.Ring) (p : ι → ℂ) : ℂ :=
    (MvPolynomial.eval p).comp (MvPolynomial.map (evalSection _ hV1).hom) q
  have hE {p : ι → ℂ} {q : P.Ring} : AnalyticAt ℂ (E q) p := AnalyticOnNhd.eval_mvPolynomial _ _ ⟨⟩
  let a (y : ComplexPoint A) (i : ι) : ℂ := PointFn.ofSection (P.val i) _ y.left
  have ev_aeval (y : ComplexPoint A) (hy : LandsIn y.left U) (q : P.Ring) :
      PointFn.ofSection (aeval P.val q) _ y.left = E q (a y) :=
    ofSection_aeval_eq_eval e (RingHom.algebraMap_toAlgebra _) P hV1 y hy q
  let F (p : ι → ℂ) (j : σ) : ℂ := E (P.relation j) p
  have hF {y : ComplexPoint A} (hy : LandsIn y.left U) : F (a y) = 0 := by
    simp [F, ← ev_aeval, hy, funext_iff]
  -- The Jacobian minor of the presentation is a unit, so the derivative of `F` at `a x` is onto,
  -- and the zeros of `F` near `a x` have a chart `c` with local inverse `g`.
  obtain ⟨c, g, hc, hc0, hg_an, hg, h_inv⟩ :=
    exists_zero_set_chart (F := F) (fun _ ↦ pi fun _ ↦ hE) (hF hx)
      (surjective_fderiv_relations P hV1 x hx (ev_aeval x hx)) h_dim
  -- Every zero p of F is the vector of coordinates of a point of U: evaluation at p kills the
  -- relations, so it factors through Γ(A, U).
  have h_pt (p : ι → ℂ) (hp : F p = 0) : ∃ y : ComplexPoint A, LandsIn y.left U ∧ a y = p :=
    exists_point_of_relations_eq_zero hV hU e (RingHom.algebraMap_toAlgebra _) P hV1 p
      (fun j ↦ congrFun hp j)
  choose! ψ hψ using h_pt
  -- `U` is a neighbourhood of its points, and sections over `U` (so the coordinates) are
  -- continuous.
  have h_near (y : ComplexPoint A) (s : Γ(A.left, U)) (hy : LandsIn y.left U) :
      (∀ᶠ t : ComplexPoint A in 𝓝 y, LandsIn t.left U) ∧
        ContinuousAt (fun t : ComplexPoint A ↦ ofSection s (CommRingCat.of ℂ) t.left) y :=
    continuousAt_complexPoint_iff.mp (continuousAt_id' y) (isRegularOn_ofSection s) hy
  have ha (y : ComplexPoint A) (hy : LandsIn y.left U) : ContinuousAt a y :=
    continuousAt_pi' (f := a) fun i ↦ (h_near y (P.val i) hy).right
  refine ⟨c ∘ a, ψ ∘ g, hc0, ?_, ?_, ?_, fun {Q} [FinComplexSpace Q] {γ'} {w} hγ h_hol ↦ ?_⟩
  · -- Left inverse: a point of `U` near `x` is determined by its coordinates, and
    -- `g (c (a y)) = a y`.
    filter_upwards [(h_near x 0 hx).left, (ha x hx).eventually h_inv] with y hy h_inv
    obtain ⟨h_in, h_a⟩ := hψ (a y) (hF hy)
    refine ⟨?_, (hc _).continuousAt.comp (ha y hy)⟩
    simp only [Function.comp_apply, h_inv (hF hy)]
    refine OverMorphism.ext (point_eq_of_ofSection_eq hU h_in hy fun s ↦ ?_)
    obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
    rw [ev_aeval _ h_in, ev_aeval _ hy, h_a]
  · -- Right inverse: `ψ (g z)` has coordinates `g z`, and `c (g z) = z`.
    filter_upwards [hg] with z ⟨hFz, hcz⟩
    simp [(hψ (g z) hFz).2, hcz]
  · -- The inverse is holomorphic: its coordinates `g` are analytic.
    refine .of_affine hU (hg.mono fun z hz ↦ (hψ _ hz.left).left) fun s ↦ ?_
    obtain ⟨q, rfl⟩ := P.aeval_val_surjective s
    refine ((hE (q := q)).comp hg_an).congr (hg.mono fun z hz ↦ ?_)
    simp [ev_aeval, hψ _ hz.left]
  · -- The coordinates of a holomorphic family are analytic; then use the chain rule.
    have h_lands : LandsIn (γ' w).left U := by rwa [hγ]
    have h_an (i : ι) :
        AnalyticAt ℂ (fun z : Q ↦ ofSection (P.val i) (CommRingCat.of ℂ) (γ' z).left) w :=
      (h_hol (isRegularOn_ofSection (P.val i)) h_lands).right
    refine ⟨(hc _).comp (pi h_an), fun v hv ↦ ?_⟩
    rw [show (c ∘ a) ∘ γ' = c ∘ fun z i ↦ ofSection (P.val i) _ (γ' z).left from rfl,
      fderiv_comp w (hc _).differentiableAt (pi h_an).differentiableAt]
    simp [isFirstOrderConst_iff.mp hv, ← Pi.zero_def, fderiv_pi, differentiableAt, h_an, h_lands]

/-- The complex points of a projective variety `A`, embedded by the linear system
`N : LineBundle A.left ι` with `ι` finite, are compact in the classical topology: they are a
continuous image of a closed subset of the unit sphere. -/
lemma LineBundle.IsProjEmbedding.compactSpace_complexPoint (hN : N.IsProjEmbedding A.hom) :
    CompactSpace (ComplexPoint A) := by
  -- The points are the continuous image of a closed subset K of the unit sphere in ℂ^ι.
  -- First the homogeneous coordinates of each point, and the closed immersion j into projective
  -- space along which N is pulled back.
  have h_coord (x : ComplexPoint A) : ∃ p : ι → ℂ, N.IsHomogeneousCoords x.left p :=
    ⟨_, hN.isLinearSystem.isHomogeneousCoords_transition (N.exists_landsIn x.left).choose_spec⟩
  obtain ⟨j, hj_closed, hj, rfl⟩ : ∃ j : A.left ⟶ ProjSpace ι ⨯ Spec (CommRingCat.of ℂ),
      IsClosedImmersion j ∧ j ≫ Limits.prod.snd = A.hom ∧
        ((hyperplaneBundle ι).pull Limits.prod.fst).pull j = N :=
    hN.exists_isClosedImmersion
  -- Each unit vector `c` gives a point `t c` of projective space, continuously in `c`.
  have h_points (c : Metric.sphere (0 : ι → ℂ) 1) : ∃ t : Spec ⟨ℂ⟩ ⟶ ProjSpace ι ⨯ Spec ⟨ℂ⟩,
      t ≫ Limits.prod.snd = 𝟙 (Spec ⟨ℂ⟩) ∧
        ((hyperplaneBundle ι).pull Limits.prod.fst).IsHomogeneousCoords t (c : ι → ℂ) := by
    -- A unit vector has a nonzero coordinate `i`.
    obtain ⟨i, hi⟩ := ne_iff.mp (ne_zero_of_mem_unit_sphere c)
    exact exists_isHomogeneousCoords (𝟙 (Spec ⟨ℂ⟩)) hi.isUnit
  choose t ht_over ht_lifts using h_points
  have ht_cont (c : Metric.sphere (0 : ι → ℂ) 1) : HasGermAt (ContinuousAt · c) t c :=
    .of_isHomogeneousCoords isProjEmbedding_projSpace (continuousAt_pi.mp (by fun_prop))
      (.of_forall ht_lifts) ht_over
  -- So the unit vectors whose point is outside the image of `j` form an open set; `K` is the rest.
  let W : Scheme.Opens (ProjSpace ι ⨯ Spec (CommRingCat.of ℂ)) :=
    ⟨(Set.range j)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have h_open : IsOpen {c | LandsIn (t c) W} :=
    isOpen_iff_mem_nhds.mpr fun c hc ↦ (ht_cont c (isRegularOn_ofSection 0) hc).left
  let K : Compacts (Metric.sphere (0 : ι → ℂ) 1) :=
    ⟨{c | LandsIn (t c) W}ᶜ, h_open.isClosed_compl.isCompact⟩
  -- For `c` in `K` the point `t c` factors through `j`.
  have h_lift (c : K) : ∃ s : Spec ⟨ℂ⟩ ⟶ A.left, s ≫ j = t c := by
    have h_mem : t c (closedPoint ℂ) ∈ Set.range j :=
      by_contra fun h ↦ c.prop (landsIn_iff_mem.mpr h)
    exact exists_lift_of_dense_preimage j _ (dense_indiscrete ⟨closedPoint ℂ, h_mem⟩)
  choose s hs using h_lift
  let f (c : K) : ComplexPoint A := homMk (s c) (by simp [← hj, reassoc_of% hs, ht_over])
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun c ↦ continuousAt_complexPoint_iff.mpr ?_
    have hv_coords (c : K) : (((hyperplaneBundle ι).pull Limits.prod.fst).pull
        j).IsHomogeneousCoords (f c).left (c.1 : ι → ℂ) := by
      rw [IsHomogeneousCoords.pull_iff, show (f c).left ≫ j = t c from hs c]
      exact ht_lifts c
    exact .of_isHomogeneousCoords hN (continuousAt_pi.mp (by fun_prop)) (.of_forall hv_coords)
      fun c ↦ Over.w (f c)
  refine Function.Surjective.compactSpace (f := f) hf fun x ↦ ?_
  -- Onto: normalise the coordinates `p` of `x` to a unit vector `c`; then `t c` is the image of `x`
  -- under `j`.
  obtain ⟨p, hp⟩ := h_coord x
  have hp_ne : p ≠ 0 := hp.ne_zero
  let c : Metric.sphere (0 : ι → ℂ) 1 :=
    ⟨(‖p‖ : ℂ)⁻¹ • p, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hp_ne)⟩
  have h_unit : IsUnit ((‖p‖ : ℂ)⁻¹) := by simpa using hp_ne
  have h_over : (x.left ≫ j) ≫ Limits.prod.snd = t c ≫ Limits.prod.snd := by simp [hj, ht_over]
  -- points with the same homogeneous coordinates are equal
  have hc : x.left ≫ j = t c :=
    isProjEmbedding_projSpace.eq_of_isHomogeneousCoords h_over
      ((IsHomogeneousCoords.pull_iff.mp hp).smul h_unit) (ht_lifts c)
        (LineBundle.exists_landsIn _ _)
  have h_base : (x.left ≫ j) (closedPoint ℂ) = (t c) (closedPoint ℂ) := by rw [hc]
  have hcK : c ∈ K := fun h ↦ landsIn_iff_mem.mp h ⟨_, h_base⟩
  exact ⟨⟨c, hcK⟩, OverMorphism.ext (by simpa [f, ← cancel_mono j, hs] using hc.symm)⟩

/-- On the complex points of an abelian variety with a projective embedding, addition and negation
are continuous: they are morphisms of schemes. -/
lemma isTopologicalAddGroup_complexPoint [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) : IsTopologicalAddGroup (ComplexPoint A) := by
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · refine continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_complexPoint_iff.mpr (.comp_hom ?_ _)
    -- Every goal that `apply_rules` leaves is a continuity side condition.
    apply_rules [HasGermAt.lift, continuousAt_complexPoint_iff.mp] <;> fun_prop
  · exact continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_complexPoint_iff.mpr
      (.comp_hom (continuousAt_complexPoint_iff.mp continuousAt_id) _)

/-- Uniformisation: an abelian variety A over ℂ, smooth of relative dimension d and embedded in
projective space by a linear system N, admits a uniformisation ℂ^d/L ≅ A(ℂ), with L a lattice in
ℂ^d. -/
lemma LineBundle.IsProjEmbedding.nonempty_uniformisation [IsAbelianScheme A]
    (hN : N.IsProjEmbedding A.hom) (hd : SmoothOfRelativeDimension d A.hom) :
    Nonempty (Uniformisation A (Fin d → ℂ)) := by
  -- `A(ℂ)` is a compact commutative topological group with a holomorphic chart at `0` in which
  -- addition is analytic, so it has an exponential map `e` (`exists_lie_exponential`). It remains
  -- to see that `e` is onto, holomorphic and immersive; translations carry the last two from `0` to
  -- any point.
  obtain ⟨φ, ψ, hφ0, hψφ, hφψ, hψ_hol, h_chart⟩ := exists_holomorphic_chart hd 0
  -- Addition and negation are morphisms of schemes, hence continuous on complex points.
  have h_group : IsTopologicalAddGroup (ComplexPoint A) := isTopologicalAddGroup_complexPoint hN
  have h_compact : CompactSpace (ComplexPoint A) := hN.compactSpace_complexPoint
  have hψ_cont : ContinuousAt ψ 0 := continuousAt_complexPoint_iff.mpr fun U f hf hU ↦
    (hψ_hol hf hU).imp_right AnalyticAt.continuousAt
  have hψ0 : ψ 0 = 0 := by simpa [hφ0] using hψφ.self_of_nhds.left
  -- Addition read in the chart is analytic: it is a holomorphic family of points through `0`.
  have h_fst : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.1).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol analyticAt_fst
  have h_snd : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.2).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol analyticAt_snd
  have h_add_hol : HolomorphicAt (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ (ψ p.1 + ψ p.2).left) 0 :=
    (HasGermAt.lift hN h_fst h_snd).comp_hom _
  have h_add : AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ φ (ψ p.1 + ψ p.2)) 0 :=
    (h_chart (γ := fun p : (Fin d → ℂ) × (Fin d → ℂ) ↦ ψ p.1 + ψ p.2) (w := 0) (by simp [hψ0])
      h_add_hol).left
  -- `e` has a lattice as kernel and image of finite index, `φ ∘ e` is analytic at `0` with
  -- derivative `1`, and homomorphisms differentiable in the chart factor linearly through `e`.
  obtain ⟨e, h_lat, he_near, he_an, he_deriv, h_index, h_univ⟩ :=
    exists_lie_exponential hφ0 (hψφ.mono fun _ ↦ And.left) (hψφ.mono fun _ ↦ And.right) hφψ hψ_cont
      h_add
  -- Near `0` we have `e = ψ ∘ (φ ∘ e)`, so `e` is a holomorphic family of points at `0`.
  have he_hol : HolomorphicAt (fun z ↦ (e z).left) 0 :=
    holomorphicAt_of_analyticAt_chart_comp hφ0 hψ_hol e he_an he_near
  -- So is its shift `w ↦ e (-z + w)` at `z`.
  have h_shift (z : Fin d → ℂ) : HolomorphicAt (fun w ↦ (e (-z + w)).left) z := by
    have he_hol_at : HolomorphicAt (fun w ↦ (e w).left) (-z + z) := by simpa using he_hol
    exact .comp (φ := fun w ↦ (e w).left) he_hol_at (by fun_prop)
  refine ⟨{ expMap := e
            lattice := e.ker.toIntSubmodule
            surjective := fun y ↦ ?_
            eq_zero_iff := fun z ↦ by tauto
            immersive := fun z ↦ ⟨?_, fun v hv ↦ ?_⟩
            universal := fun γ hγ ↦ ?_ }⟩
  · -- Onto: multiplication by the index `m ≠ 0` of the image is surjective, so `y` lifts to a
    -- complex point `x`; then `y = m • x` lies in the image.
    obtain ⟨x, hx⟩ :
        ∃ x : Spec (CommRingCat.of ℂ) ⟶ A.left, x ≫ (e.range.index • 𝟙 A).left = y.left :=
      exists_point_over _ ((IsAbelianScheme.nsmul_surjective _ h_index.index_ne_zero).surj _)
    have hxy : homMk x (by simp [← y.w, ← hx]) ≫ (e.range.index • 𝟙 A) = y := OverMorphism.ext hx
    rw [← hxy]
    simpa [comp_nsmul] using e.range.nsmul_index_mem _
  · -- Holomorphic at `z`: `e w` is the translate of `e (-z + w)` by `e z`.
    simpa [← comp_left, comp_add] using (h_shift z).comp_hom (translation (e z)).left
  · -- Immersive at `z`: the translate `w ↦ e (-z + w)` by `-e z` is still constant to first order
    -- in the direction `v`, and in the chart it has derivative `1` at `z`.
    have h_still : IsFirstOrderConst (fun w ↦ (e (-z + w)).left) z v := by
      simpa [IsFirstOrderConst, ← comp_left, add_comm, comp_add] using
        hv.comp_hom (translation (-e z)).left
    have he_deriv_at : HasFDerivAt (φ ∘ e) (.id ℂ _) (-z + z) := by simpa using he_deriv
    have h_deriv : HasFDerivAt (φ ∘ fun w ↦ e (-z + w)) (.id ℂ _) z :=
      (hasFDerivAt_comp_add_left (f := φ ∘ e) _).mpr he_deriv_at
    have h_zero : fderiv ℂ (φ ∘ fun w ↦ e (-z + w)) z v = 0 :=
      (h_chart (γ := fun w ↦ e (-z + w)) (w := z) (by simp) (h_shift z)).right v h_still
    rw [h_deriv.fderiv] at h_zero
    simpa using h_zero
  · -- Universal: a homomorphism holomorphic at `0` is continuous, and differentiable in the chart.
    exact h_univ γ (continuousAt_complexPoint_iff.mpr fun U f hf hU ↦
      (hγ hf hU).imp_right AnalyticAt.continuousAt) (h_chart γ.map_zero hγ).left.differentiableAt

end New
end GRHReadable
end


