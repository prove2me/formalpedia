-- Prove2me | Definitions.hex_d0.hex_a8.Def_GRHReadableT108
-- name    : GRHReadableT108
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:34:13.899859+00:00
-- url     : https://prove2.me/theorems/d0a8ae8a-b90d-5ba2-a392-a31191278014
-- title:
--   Definitions bundle GRHReadableT108 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 126 declarations of that development: 12 definitions, 1 inductive type or structure, 3 instances and 110 theorems. The definitions and types are `GRHReadable.New.IsLiftWeight`, `GRHReadable.New.IsSplitLevel`, `GRHReadable.New.IsSplitLevel.liftFn`, `GRHReadable.New.IsSplitLevel.reduction`, `GRHReadable.New.IsSplitLevel.residueEquiv`, `GRHReadable.New.PrimePadicIso.place`, `GRHReadable.New.StdClasses`, `GRHReadable.New.embValRing`, `GRHReadable.New.reducePiPrime`, `GRHReadable.New.residueOverN`, `GRHReadable.New.scalarFin`, `GRHReadable.New.schurCoeffPoly`, `GRHReadable.New.transporter`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.HeckeEigenforms`, `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.CM.FormalGroup.FormalParameter`, `Lib.CM.FormalGroup.InseparableDegree`, `Lib.CM.FormalGroup.PrimeNotation`, `Lib.CM.Integrality.LogTheta`, `Lib.Weil.CompactLift.ThetaKernelDefs`, `Lib.Weil.DualPair.FiniteAction`, `Lib.Weil.DualPair.WeilAction`, `New.Derivatives.FormalGroup.Exponent`, `New.Derivatives.FormalGroup.FrobeniusCongruence`, `New.Derivatives.FormalGroup.Resolution`, `New.Reduction.Lattices.TwistedLattice`, `New.UpperBound.Objects.LiftLawsModuloN`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093` and `GRHReadableT094` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT126`, `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT132`, `GRHReadableT133`, `GRHReadableT134`, `GRHReadableT137`, `GRHReadableT138` and `GRHReadableT139`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_73.hex_3b.Def_GRHReadableT094

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.HeckeEigenforms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms

This file concerns algebraic modular forms. These are functions on a group that transform on the
left by a representation of a group `Γ` embedded in it, and on the right by a character of a level.
`New.levelSpace π K χ` is the space of vectors on which `K` acts through `χ`.

## Main definitions and results

* `New.deltaForm`: the form supported on one double coset, made from a vector. Its values are sums
  over the finite sets `New.transporter` (`New.deltaForm_apply`); `New.classSum_deltaForm` gives the
  class sum of its values under an invariant family of additive maps `W →+ ℂ`.
* `New.freeLevelEquiv`, `New.finrank_levelSpace_smoothFormRep`: at a sufficiently small level, also
  called free (all `New.classAut` trivial), forms are arbitrary families of values, so the dimension
  is the class number times `finrank ℂ W`.
* `New.Space.exists_isUnitary_formTranslation`: right translation `New.Space.formTranslation` on the
  forms `New.Space.forms` of weight `κ` has an invariant positive definite scalar product.
* `New.Space.finite_formTranslation_levelSpace`: the eigenforms of an open level for
  `New.Space.formTranslation` form a finite-dimensional space.
* `New.hasHeckePolyAt_iff`: a form has a Hecke polynomial at a split place exactly when it is
  spherical there and an eigenvector of the Hecke operators there, the polynomial being formed from
  the eigenvalues.
* `New.le_span_isSphericalOff`: a finite-dimensional Hecke-stable space of forms fixed by the
  integral points trivial at `S` is spanned by simultaneous eigenforms.

Notions from other files:
* `New.Space E n ε`: a hermitian space with a point, given by a matrix J over a field E with a CM
  structure (`CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(ε) at the infinite places and 1 at
  the finite places; the signs `ε = 1` give the definite spaces.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep` for
  a weight κ : `New.Weight E`; values lie in `WeylIndex n κ.1 → ℂ`.
* `New.HasFiniteType Γ K`: `K` is compact and open, `Γ \ G / K` is finite and every group
  `New.classAut Γ K g`, which is `Γ ∩ g K g⁻¹`, is finite.
* `New.classSum Γ K f`: the sum over the classes `c`, with representative `g_c`, of
  `f g_c / #(Γ ∩ g_c K g_c⁻¹)`.

## Relation to the literature

Known result: Finite dimension of spaces of algebraic modular forms and the Hecke eigenforms
spanning them. Related files: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and, for congruence
subgroups and level structures, `Lib.Adelic.Unitary.CongruenceLevels`.
-/

/-!
## Algebraic forms of a level: delta forms, values on classes, dimension

Algebraic forms on a group `G` are defined for a homomorphism `e : Γ →* G` (assumed injective from
the delta forms on), a representation `ρ` of `Γ` on a complex vector space `W`, a level `K ≤ G` and
a character `χ` of `K`. They are the vectors of `New.levelSpace` for the representation
`New.smoothFormRep` of `G` by right translation. Each form is a smooth function `φ : G → W`. For an
element `φ` of the subtype `levelSpace (smoothFormRep e ρ) K χ`, `φ.val.val` is the function.
-/

namespace New

open _root_.DoubleCoset _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.LinearMap _root_.GRHReadable.New.HasFiniteType _root_.Module

variable {G Γ W : Type*} [Group G] [Group Γ] {K : Subgroup G} [AddCommGroup W] [Module ℂ W]
  {e : Γ →* G} {ρ : Representation ℂ Γ W} {χ : K →* ℂ} [TopologicalSpace G]

/-- Let `φ : G → W` be a smooth form (left equivariant for `e` and `ρ`, with open right stabiliser)
on which `K` acts by right translation through `χ`. Then `φ (e γ * g * k) = χ k • ρ γ (φ g)`. -/
lemma levelSpace_smoothFormRep_apply [IsTopologicalGroup G] {φ : SmoothForm e ρ}
    (hφ : φ ∈ levelSpace (smoothFormRep e ρ) K χ) (γ : Γ) (g : G) (k : K) :
    φ.val (e γ * g * k) = χ k • ρ γ (φ.val g) := by
  rw [← φ.property.right γ g]
  exact congrFun (congrArg Subtype.val (hφ k)) (e γ * g)

/-- The trivial character is trivial near `1`. -/
instance instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions : Fact ((1 : K →* ℂ) =ᶠ[nhds 1] 1) := ⟨.rfl⟩

variable (e ρ χ)
  [o : Fact (χ =ᶠ[nhds 1] 1)] -- `χ` is trivial near `1`
  [H : HasFiniteType e.range K] -- `K` is compact open, with finitely many classes and finite
                                -- stabilisers
  [i : Fact (Injective e)] -- `e` is injective

/-! ### Forms supported on one class -/

variable (K) in
/-- For injective `e` and `K` of finite type for `e(Γ)`, the finite set of the `γ : Γ` with
`x⁻¹ * e γ * y ∈ K`. -/
noncomputable def transporter (x y : G) : Finset Γ :=
  (exists_transporter e.range i.out .rfl K x y).choose

/-! ### Dimension -/

end New

/-! ## Unitarity of right translation and finiteness at open level -/

/-!
## Hecke polynomials and spanning by eigenforms for forms spherical off a finite set

The forms here live on a definite unitary space and have maximal level off a finite set `S`.

`New.Gf` is the finite adelic unitary group, `New.stdLevel` its integral points,
`New.maxCompactAt n w` those supported at `w, w̄`, `New.Gf.trivialOn n S` the elements trivial at
`S`.

* `New.exists_inf_trivialOn_le`: an open subgroup contains the integral points trivial at some
  finite set `S`, which avoids each `w, w̄` for which the subgroup contains `maxCompactAt n w`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

namespace New

open _root_.NormedField _root_.GRHReadable.New.Space _root_.IsUltrametricDist _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function
open _root_.NumberField (InfinitePlace)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {p : ℕ} [Fact p.Prime]
  (g d : Gf E n) {k : Gf E n}

/-! ### Weak approximation above `p` and properties of the gauge -/

variable [ι : PadicPlace p] {ξ : WeylIndex n κ → ℂ}

/-! ### Integral forms -/

/-- The valuation ring O_ι ⊂ ℂ of complex numbers whose image under ι : ℂ → ℂ_p has absolute
value at most 1. -/
noncomputable abbrev embValRing : ValuationSubring ℂ := (valuation.comap ιₚ).valuationSubring

end New

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

section ClassReps

open _root_.NumberField _root_.DoubleCoset

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} (K : Subgroup (Gf E n)) {χ : K →* ℂ}

/-- The set of classes of the standard space I_n for a subgroup K: double cosets of the finite
adelic unitary group by its rational points on the left and K on the right. -/
abbrev StdClasses : Type := DoubleCosets (stdSpace E n).Γf K

end New

end ClassReps

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.PrimeNotation
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Notation at a prime, and elements of prime-power norm at split primes

For primes `p` and `d ≡ 7 mod 8`, the file defines the numbers and sets of exponents attached to `p`
and the imaginary quadratic field `K = ℚ(√-d)`, and computes them when `p` is split, inert or
ramified. For a prime `p` that splits in `K`, it then finds an element whose norm is a power of `p`
and whose conjugate is a unit at the `p`-adic place.

The statements use the following notions, for primes `p` and `d`; from `piPrime_mem_quadInt` on,
`d ≡ 7 mod 8` is assumed, and `quadInt d` is the ring of integers of `K` inside `ℂ`.

* `chiK d p`: the Legendre symbol `(p / d)`; for `d ≡ 7 mod 8` it is `1`, `-1`, `0` when `p` is
  split, inert, ramified in `K`.
* `primeNorm d p`, also written `q_p`: `p ^ 2` if `(p / d) = -1`, and `p` otherwise.
* `ιₚ : ℂ →+* ℂ_[p]`: the embedding given by an instance `PadicPlace p`; the valuation `v` of
  `ℂ_[p]` with `v(p) = 1` is expressed by `‖x‖ = p ^ (-v(x))`.

## Main definitions and results

* `New.piPrime`, `New.piPrimeValuation`: the number `π_p`, which is `√-d` for `p = d` and `p`
  otherwise, and its valuation `v(π_p)`, which is `1 / 2` for `p = d` and `1` otherwise.
* `New.varpiValuation`, `New.gammaPrime`: the numbers `ρ_p = v(π_p) / (q_p - 1)` and
  `γ_p = 1 / (p - 1) - ρ_p`.
* `New.partnerExponents`, `New.positivePartnerExponents`: the sets `I_p°` and `I_p`. The set `I_p°`
  consists of the odd numbers if `p` is inert, of all numbers if `p = d`, and is empty if `p`
  splits; `I_p` consists of its positive elements.
* `New.hasSum_gammaPrime`: `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.
* `New.piPrime_mul_conj`, `New.norm_piPrime`, `New.norm_piPrime_eq_rpow_pow`: the norm of `π_p` at a
  non-split prime, its valuation, and the relation `v(π_p) = (q_p - 1) ρ_p`.
* `New.exists_mul_conj_eq_pow`: for a prime `p` that splits in `K` there is an `α` in the ring of
  integers with `α ᾱ` a positive power of `p` and `ᾱ` a `p`-adic unit; the proof takes a generator
  of a power of the prime of `K` induced by the `p`-adic place.

## Relation to the literature

Known result: decomposition of primes in `ℚ(√-d)` and elements of prime-power norm at split primes.
The existence of `α` follows from the finiteness of the class group. The numbers `ρ_p`, `γ_p` and
the sets of exponents are notation, and the sum for `γ_p` is a geometric series.
-/

section PrimeNotation

open _root_.ComplexConjugate

namespace New

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

lemma ne_of_chiK_ne_zero {d p : ℕ} [Fact d.Prime] (hp : chiK d p ≠ 0) : p ≠ d :=
  fun h ↦ hp (by rw [h, chiK_self])

lemma varpiValuation_nonneg (d p : ℕ) [Fact p.Prime] [Fact d.Prime] : 0 ≤ varpiValuation d p :=
  div_nonneg (piPrimeValuation_pos d p).le (sub_nonneg.2 (mod_cast (one_lt_primeNorm d p).le))

/-! ### The sets `I_p°` and `I_p` of exponents -/

lemma partnerExponents_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    partnerExponents d p = {e : ℕ | Odd e} := by
  simp [partnerExponents, h_inert, ne_of_chiK_ne_zero (d := d) (p := p) (by simp [h_inert])]

/-! ### The norm and the valuation of `π_p` -/

/-- With `v` the valuation given by the `p`-adic embedding `ιₚ`, so that `‖ιₚ x‖ = p ^ (-v(x))`,
one has `v(π_p) = (q_p - 1) ρ_p`. Here `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise,
`q_p = primeNorm d p` is `p ^ 2` if `p` is inert in `ℚ(√-d)` and `p` otherwise, and
`ρ_p = varpiValuation d p`, for a prime `d ≡ 7 mod 8`. -/
lemma norm_piPrime_eq_rpow_pow (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ = ((p : ℝ) ^ (-varpiValuation d p)) ^ (primeNorm d p - 1) := by
  have hq : (1 : ℝ) < primeNorm d p := mod_cast one_lt_primeNorm d p
  have h_exponent :
      -varpiValuation d p * ((primeNorm d p - 1 : ℕ) : ℝ) = -piPrimeValuation d p := by
    rw [Nat.cast_pred (zero_lt_one.trans (one_lt_primeNorm d p)), varpiValuation, neg_mul,
      div_mul_cancel₀ _ (sub_pos.2 hq).ne']
  rw [norm_piPrime, ← Real.rpow_mul_natCast p.cast_nonneg, h_exponent]

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/

section SplitGenerator

open _root_.NumberField _root_.ComplexConjugate

namespace New
/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let `w`
be a prime of `K = QuadField d = ℚ(√-d)` that contains `p`. Then `w` differs from its complex
conjugate `star w`. Here `FinPlace` is the type of nonzero prime ideals of the ring of integers. -/
lemma QuadField.star_ne_of_chiK_eq_one {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p = 1) (w : FinPlace (QuadField d))
    (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) : star w ≠ w := by
  intro h_star
  -- The residue field has `p` elements, so `betaK d = (1 + √-d) / 2` is congruent to an integer
  -- `n`. If `w` is its own conjugate, `star (betaK d)` is congruent to `n` too; their difference
  -- `sqrtNegDInt d = √-d` is then in `w`, so `p ∣ d`.
  have h_card : Nat.card (𝓞 (QuadField d) ⧸ w.asIdeal) = p :=
    (q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
  have : Nontrivial (𝓞 (QuadField d) ⧸ w.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  obtain ⟨n, hn⟩ :
      ∃ n : ℤ, n • (1 : 𝓞 (QuadField d) ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal (betaK d) :=
    mem_zmultiples_of_prime_card h_card one_ne_zero
  have h_mem : betaK d - n ∈ w.asIdeal := Ideal.Quotient.eq.1 (by rw [← hn, map_intCast, zsmul_one])
  have h_star_mem : star (betaK d - n) ∈ w.asIdeal := mem_star_place.1 (by rwa [h_star])
  have h_sqrt : sqrtNegDInt d ∈ w.asIdeal := by
    have h_sub : betaK d - n - star (betaK d - n) = sqrtNegDInt d := by simp [star_betaK]; ring
    simpa only [h_sub] using w.asIdeal.sub_mem h_mem h_star_mem
  have h_dvd : p ∣ d := (w.natCast_mem_iff_dvd hw).1
    (by simpa only [sqrtNegDInt_sq, neg_mem_iff] using w.asIdeal.pow_mem_of_mem h_sqrt 2 two_pos)
  exact ne_of_chiK_ne_zero (by simp [hp]) ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h_dvd)

/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let
`ιₚ : ℂ →+* ℂ_[p]` be the embedding given by a `p`-adic place. Then there are an exponent `h` and
a number `α` such that `h ≠ 0`, `α` lies in `quadInt d` (the ring of integers of `K = ℚ(√-d)`
inside `ℂ`), `α` has norm `p ^ h`, and `ιₚ (conj α)` is a unit: take a generator of the `h`-th
power of the prime of `K` that `ιₚ` induces. -/
lemma exists_mul_conj_eq_pow {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    (hp : chiK d p = 1) : ∃ (h : ℕ) (α : ℂ),
    h ≠ 0 ∧
    α ∈ quadInt d ∧
    α * conj α = p ^ h ∧
    ‖ιₚ (conj α)‖ = 1 := by
  let σ : QuadField d →+* ℂ_[p] := ιₚ.domRestrict (QuadField d)
  let w : FinPlace (QuadField d) := placeOfEmb σ
  have hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal := natCast_mem_placeOfEmb σ
  obtain ⟨h, h_ne, a, ha⟩ : ∃ h ≠ 0, ∃ a : 𝓞 (QuadField d), w.asIdeal ^ h = .span {a} :=
    exists_ideal_pow_eq_span_singleton w.asIdeal
  have hq : w.asIdeal.absNorm = p := (QuadField.q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
  have h_norm : a * star a = p ^ h := by
    rw [← QuadField.absNorm_span_eq_mul_star, ← ha, map_pow, hq, Nat.cast_pow]
  -- If `ā` were in `w`, the conjugate prime would contain `w ^ h` and so be equal to `w`.
  have h_notMem : star a ∉ w.asIdeal := fun h_mem ↦ by
    have h_le : w.asIdeal ^ h ≤ (star w).asIdeal := by simpa [ha] using mem_star_place.2 h_mem
    exact QuadField.star_ne_of_chiK_eq_one hp w hw (IsDedekindDomain.HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le (star w).isPrime.ne_top ((star w).isPrime.le_of_pow_le h_le)).symm)
  have h_unit : ‖σ (star a : 𝓞 (QuadField d))‖ = 1 :=
    (norm_ringOfIntegers_le σ _).eq_of_not_lt (mt (mem_placeOfEmb σ _).2 h_notMem)
  refine ⟨h, (a : QuadField d), h_ne, ⟨a, rfl⟩, ?_, by simpa [σ] using h_unit⟩
  simpa using congr_arg (fun x : 𝓞 (QuadField d) ↦ ((x : QuadField d) : ℂ)) h_norm

end New

end SplitGenerator
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.InseparableDegree
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The inseparable degree

For `α ∈ 𝒪_K` let `o(α)` be the order in `y` of `y(α z) ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`.

* `New.CMLattice.insepDegree_le`: `o(α) ≤ α ᾱ` for `α ≠ 0`, since `x(α z)` is, up to a unit, an
  integral polynomial in `x` with a unit coefficient in a degree at most `α ᾱ`.
* `New.CMLattice.insepDegree_piPrime_le`: `o(π_p) ≤ q_p` for every prime `p`.

## Notation

* `C : CMLattice d` is a lattice `Λ` stable under `𝒪_K = quadInt d`, the ring of integers of
  `K = ℚ(√-d)` in `ℂ`, with a point `t = C.t` of order two modulo `Λ`.
* `ιₚ : ℂ →+* ℂ_[p]` is the chosen place, `𝒪 = valRingCp p` is the valuation ring of `ℂ_[p]`, and
  `seriesToCp` is the inclusion `𝒪[[X]] → ℂ_[p][[X]]`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its coefficients.
* `x` and `y` are the series of `C.translatedX` and `C.translatedY`, the coordinates of the curve
  `y ^ 2 + a₁ x y = x ^ 3 + x` at `z + t`, and `C.integralSeriesRing` is the ring `𝒪[[y]]`; `σ` is
  the sigma function of `Λ` and `θ = C.θ` its normalised twisted translate by `t`, with `θ(0) = 1`
  and `σ ^ 2 = x θ ^ 2`.

## Relation to the literature

Known result: the inseparable degree of the reduction of an isogeny is at most its degree. This
gives the bound on the height of the formal group in Deuring's criterion. Sources: Deuring, Die
Typen der Multiplikatorenringe elliptischer Funktionenkörper; Blake, A Deuring criterion for abelian
varieties, arXiv 1311.5454, Theorem 1.1; Bluher, Formal groups, elliptic curves, and some theorems
of Couveignes, ANTS-III, LNCS 1423 (1998), 3.2 and 6.1 (numbering of arXiv math/9708215).
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsLocalRing _root_.ComplexConjugate

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` without constant term whose linear coefficient has
norm one has the reduced order (the order in `y` modulo the maximal ideal) one. -/
lemma reducedOrder_eq_one {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (hT₁ : ‖coeff 1 T‖ = 1) : C.reducedOrder T = 1 := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hT
  rw [constantCoeff_subst_eq C.constantCoeff_taylorVia_translatedY] at hT₀
  rw [coeff_one_subst C.constantCoeff_taylorVia_translatedY, coeff_one_taylorVia_translatedY,
    mul_one] at hT₁
  rw [reducedOrder_subst_translatedY, ← Nat.cast_one, order_eq_nat]
  have hu₁ : IsUnit (coeff 1 u) := isUnit_integer_iff_norm_eq_one.2 hT₁
  simp [show constantCoeff u = 0 from Subtype.ext hT₀, hu₁]

variable [PrimeSevenModEight d]

/-- The Taylor series `x = y ^ 2 + ⋯` of `C.translatedX` has the reduced order (the order in `y`
modulo the maximal ideal) two. -/
lemma reducedOrder_translatedX : C.reducedOrder (taylorVia ιₚ C.translatedX) = 2 := by
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have hy : y ∈ C.integralSeriesRing := C.isSeriesGenerator_translatedY.generator_mem
  -- The cubic reads `x u = y ^ 2` with the unit `u = 1 + x ^ 2 - a₁ y`.
  let u : ℂ_[p]⟦X⟧ := 1 + x ^ 2 - ιₚ C.a₁ • y
  have hu : u ∈ C.integralSeriesRing := sub_mem (add_mem (one_mem _) (pow_mem hx 2))
    (C.isSeriesGenerator_translatedY.smul_mem C.norm_a₁_le_one hy)
  have h_cubic : x * u = y * y := by
    simp only [u, smul_eq_C_mul]
    linear_combination -C.taylorVia_curve_eq ιₚ
  have hu₀ : C.reducedOrder u = 0 := C.reducedOrder_eq_zero hu
    (by simp [u, x, y, translatedX, constantCoeff_taylorVia, translatedY_zero])
  have hy₁ : C.reducedOrder y = 1 := C.reducedOrder_eq_one hy
    C.constantCoeff_taylorVia_translatedY (by simp [y])
  calc
    C.reducedOrder x = C.reducedOrder (x * u) := by rw [C.reducedOrder_mul hx hu, hu₀, add_zero]
    _ = 2 := by rw [h_cubic, C.reducedOrder_mul hy hy, hy₁, one_add_one_eq_two]

/-- An element `α` of the ring of integers `quadInt d` that is a unit at the place `ιₚ` has the
inseparable degree one. -/
lemma insepDegree_eq_one {α : ℂ} (hα : α ∈ quadInt d) (hα_unit : ‖ιₚ α‖ = 1) :
    C.insepDegree α = 1 := by
  refine C.reducedOrder_eq_one (C.rescale_translatedY_mem_of_mem_quadInt hα) ?_ ?_
  · simp [constantCoeff_rescale]
  · simp [coeff_rescale, hα_unit]

lemma insepDegree_pow {α : ℂ} (hα : α ∈ quadInt d) (n : ℕ) :
    C.insepDegree (α ^ n) = C.insepDegree α ^ n := by
  induction n with
  | zero => simpa using C.insepDegree_eq_one (one_mem _) (by simp)
  | succ n ih => rw [pow_succ, C.insepDegree_mul (pow_mem hα n) hα, ih, pow_succ]

/-- Let `R` be a complex polynomial whose coefficients are integral at the place `ιₚ` and whose
coefficient of degree `i` is a unit there. Then `R(x)` has the reduced order (the order in `y`
modulo the maximal ideal) at most `2 i`, where `x` is the series of `C.translatedX`. -/
lemma reducedOrder_aeval_translatedX_le {R : Polynomial ℂ} (hR : ∀ j : ℕ, ‖ιₚ (R.coeff j)‖ ≤ 1)
    {i : ℕ} (hi : ‖ιₚ (R.coeff i)‖ = 1) :
    C.reducedOrder ((R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)) ≤ 2 * i := by
  obtain ⟨S, hS⟩ : ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = (R.map ιₚ : Polynomial ℂ_[p]) :=
    mem_range_seriesToCp.2 (by simpa using hR)
  have h_coeff : ((coeff i S : valRingCp p) : ℂ_[p]) = ιₚ (R.coeff i) :=
    (congrArg (coeff i) hS).trans (by simp)
  have h_unit : IsUnit (coeff i S) := isUnit_integer_iff_norm_eq_one.2 (by rw [h_coeff, hi])
  have h_order : (S.map (residue (valRingCp p))).order ≤ i :=
    order_le i (h_unit.map (residue (valRingCp p))).ne_zero
  have hx₀ : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by
    simp [translatedX, constantCoeff_taylorVia]
  rw [← subst_coe (.of_constantCoeff_zero' hx₀), ← hS,
    C.reducedOrder_subst C.taylorVia_translatedX_mem_integralSeriesRing hx₀,
    C.reducedOrder_translatedX, mul_comm]
  gcongr

/-- **Inseparable degree.** Let `d` be a prime ≡ 7 mod 8 and fix a `p`-adic place of ℂ. Let
`C : CMLattice d` be a CM lattice: a lattice stable under the integers of ℚ(√-d), with a point `t`
of order two scaled so that `℘''(t) = 2` and a square root of `12 ℘(t)`, and with neither `ω t` nor
`ω̄ t` in the lattice, where `ω = (1 + √-d) / 2`. If `α ≠ 0` lies in the ring of integers
`quadInt d` of `ℚ(√-d)` and `α ᾱ = ν`, then `C.insepDegree α` is at most `ν`; this is the order in
`y` of `y(α z)` modulo the maximal ideal of `𝒪` at the chosen place, where `y` is the Taylor series
of `C.translatedY`. -/
lemma insepDegree_le {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.insepDegree (p := p) α ≤ ν := by
  -- We have `x(α z) v ^ 2 = R(x)` with the unit `v = θ(α z) / θ ^ ν`; compare the orders.
  obtain ⟨R, hR_int, ⟨i, hi_le, hi_unit⟩, hR⟩ :=
    C.exists_rescale_sigma_sq_eq (p := p) hα hα₀ hν
  obtain ⟨v, hv, hv₀, hθ⟩ := C.exists_rescale_theta_eq_pow_mul_of_mem_quadInt (p := p) hα hν
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have h_key : rescale (ιₚ α) x * (v * v) = (R.map ιₚ).aeval x := by
    have hθ_unit : IsUnit (taylorVia ιₚ C.θ) :=
      isUnit_iff_constantCoeff.2 (by simp [constantCoeff_taylorVia, theta_zero])
    refine (hθ_unit.pow (2 * ν)).mul_left_cancel ?_
    rw [← hR, taylorVia_sigma_sq, map_mul, map_pow, hθ]
    ring
  have hv_order : C.reducedOrder (v * v) = 0 :=
    C.reducedOrder_eq_zero (mul_mem hv hv) (by simp [hv₀])
  have hx_rescale : rescale (ιₚ α) x ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_mem_quadInt hα) hx
  have h_two : 2 * C.insepDegree α ≤ 2 * ν := calc
    2 * C.insepDegree α = C.reducedOrder (rescale (ιₚ α) x * (v * v)) := by
      rw [C.reducedOrder_mul hx_rescale (mul_mem hv hv), hv_order, add_zero,
        C.reducedOrder_rescale hα hx, C.reducedOrder_translatedX]
    _ ≤ 2 * i := by
      rw [h_key]
      exact C.reducedOrder_aeval_translatedX_le hR_int hi_unit
    _ ≤ 2 * ν := by gcongr
  exact (ENat.mul_le_mul_left_iff two_ne_zero (ENat.ofNat_ne_top 2)).1 h_two

/-- **Inseparable degree of `π_p`.** For every prime `p` the inseparable degree of `π_p` (the order
in `y` of `y(π_p z)` modulo the maximal ideal) is at most `q_p`. Here `π_p = piPrime d p` is `√-d`
for `p = d` and `p` otherwise, and `q_p = primeNorm d p` is the norm of a prime of `ℚ(√-d)` above
`p`. A case of Deuring's criterion: the formal group of the reduction has height at most one at
split primes and at most two at the others. -/
lemma insepDegree_piPrime_le : C.insepDegree (p := p) (piPrime d p) ≤ primeNorm d p := by
  obtain hp | hp := ne_or_eq (chiK d p) 1
  · exact C.insepDegree_le (piPrime_mem_quadInt d) (piPrime_ne_zero d) (piPrime_mul_conj d hp)
  -- For split `p` (`chiK d p = 1`) we have `π_p = q_p = p`, and `p ^ h = α ᾱ` with `‖ιₚ ᾱ‖ = 1`.
  obtain ⟨h, α, h_ne, hα, h_norm, h_unit⟩ : ∃ (h : ℕ) (α : ℂ),
      h ≠ 0 ∧ α ∈ quadInt d ∧ α * conj α = p ^ h ∧ ‖ιₚ (conj α)‖ = 1 :=
    exists_mul_conj_eq_pow hp
  have hα₀ : α ≠ 0 := fun hα_zero ↦ by simp [hα_zero] at h_unit
  have h_pow : C.insepDegree p ^ h ≤ (p : ℕ∞) ^ h := calc
    C.insepDegree p ^ h = C.insepDegree α * C.insepDegree (conj α) := by
      rw [← C.insepDegree_pow (natCast_mem _ p), ← h_norm,
        C.insepDegree_mul hα (conj_mem_quadInt hα)]
    _ = C.insepDegree α := by rw [C.insepDegree_eq_one (conj_mem_quadInt hα) h_unit, mul_one]
    _ ≤ (p : ℕ∞) ^ h := by exact_mod_cast C.insepDegree_le hα hα₀ (by rw [h_norm, Nat.cast_pow])
  have hpd : p ≠ d := by grind [chiK_cases d p]
  rw [show primeNorm d p = p by simp [primeNorm, hp], piPrime, ite_eq_right hpd]
  by_contra! h_lt
  exact (WithTop.pow_lt_pow_left h_lt h_ne).not_ge h_pow

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.LogTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`: `√-d g''(0)` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

section NegLogTheta

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology _root_.ComplexConjugate

namespace New

/-- For a series `g` without constant term, `exp (s g)` depends continuously on `s`. -/
lemma continuous_expSubst_smul {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : Continuous fun s : ℂ_[p] ↦ expSubst (s • g) := by
  simp only [expSubst, ← subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero' hg₀)]
  exact (continuous_subst (.of_constantCoeff_zero' hg₀)).comp (continuous_rescale (exp ℂ_[p]))

namespace CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- Let `Λ` be the lattice of `C`, `t` its 2-torsion point and `θ` its theta function. For
`z + t ∉ Λ`, we have `θ'(z)² = θ(z) θ''(z) + (−θ''(0) + x(z)) θ(z)²`, where `x(z) = ℘(z + t) − ℘(t)`
is `translatedX`. This is the equation `g'' = g''(0) + x(z)` for `g = -log θ`, multiplied by `θ²`;
here `g''(0) = -θ''(0)`. -/
lemma deriv_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) : deriv C.θ z ^ 2 =
    C.θ z * deriv (deriv C.θ) z + (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2 := by
  -- Differentiate the addition formula for `θ(z + w) θ(z - w)` twice in `w`, at `w = 0`.
  have h_left : deriv (fun v ↦ deriv (fun w ↦ C.θ (z + w) * C.θ (z - w)) v) 0 =
      deriv (deriv C.θ) z * C.θ z + -(deriv C.θ z * deriv C.θ z) +
        (C.θ z * deriv (deriv C.θ) z + -(deriv C.θ z * deriv C.θ z)) := by
    simp (disch := fun_prop) [deriv_comp_const_add, deriv_comp_const_sub]
  have h_right : deriv (fun v ↦ deriv
      (fun w ↦ C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2)) v) 0 =
      C.θ z ^ 2 * (2 * deriv (deriv C.θ) 0 - C.translatedX z * 2) := by
    simp (disch := fun_prop) [C.deriv_theta_zero, C.theta_zero, sigma_apply_zero, deriv_sigma_zero]
  rw [funext (C.theta_add_mul_theta_sub hz), h_right] at h_left
  linear_combination (1 / 2 : ℂ) * h_left

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

lemma constantCoeff_negLogTheta : constantCoeff C.negLogTheta = 0 := by
  rw [negLogTheta, map_neg, constantCoeff_logOf C.constantCoeff_taylorVia_theta, neg_zero]

lemma taylorVia_theta_eq_expSubst : taylorVia ιₚ C.θ = expSubst (-C.negLogTheta) := by
  rw [negLogTheta, neg_neg, expSubst_logOf C.constantCoeff_taylorVia_theta]

/-- The Taylor series `θ` satisfies `θ'² = θ θ'' + (g''(0) + x) θ²`, with `g''(0) = -θ''(0)` and
`x = translatedX`. -/
lemma derivative_taylorVia_theta_sq : d⁄dX _ (taylorVia ιₚ C.θ) ^ 2 =
    taylorVia ιₚ C.θ * d⁄dX _ (d⁄dX _ (taylorVia ιₚ C.θ)) +
      (PowerSeries.C (ιₚ (-deriv (deriv C.θ) 0)) + taylorVia ιₚ C.translatedX) *
        taylorVia ιₚ C.θ ^ 2 := by
  have h_tay : map ιₚ (taylorAtZero fun z : ℂ ↦ deriv C.θ z ^ 2) =
      map ιₚ (taylorAtZero fun z : ℂ ↦ C.θ z * deriv (deriv C.θ) z +
        (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2) :=
    congrArg (map ιₚ) (C.taylorAtZero_congr fun z hz ↦ C.deriv_theta_sq hz)
  simp (disch := fun_prop) only [taylorAtZero_pow, taylorAtZero_add, taylorAtZero_mul,
    taylorAtZero_const] at h_tay
  simpa only [taylorVia, derivative_taylorVia, map_add, map_mul, map_pow, map_C] using h_tay

/-- Let `ιₚ : ℂ → ℂ_[p]` be a `p`-adic place. Let `g = -log θ` be the negative logarithm, normalised
by `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of `C`, read in `ℂ_[p]`. Let
`x` be the Taylor series of `translatedX`, `x(z) = ℘(z + t) − ℘(t)` for the 2-torsion point `t`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. Then `g'' = g''(0) + x` as power series, where the
constant `g''(0)` is twice the second coefficient of `g`. -/
lemma derivative_derivative_negLogTheta : d⁄dX _ (d⁄dX _ C.negLogTheta) =
    .C (2 * coeff 2 C.negLogTheta) + taylorVia ιₚ C.translatedX := by
  set θ : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.θ
  set c : ℂ_[p] := ιₚ (-deriv (deriv C.θ) 0)
  have h_ser : d⁄dX _ θ ^ 2 =
      θ * d⁄dX _ (d⁄dX _ θ) + (.C c + taylorVia ιₚ C.translatedX) * θ ^ 2 :=
    C.derivative_taylorVia_theta_sq
  have h_first : d⁄dX _ θ = -(θ * d⁄dX _ C.negLogTheta) := C.derivative_taylorVia_theta
  have h_second : d⁄dX _ (d⁄dX _ θ) = -(θ * d⁄dX _ (d⁄dX _ C.negLogTheta) +
      d⁄dX _ C.negLogTheta * d⁄dX _ θ) := by
    conv_lhs => rw [h_first, map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hθ_ne : θ ≠ 0 := fun h_zero ↦ by
    have h_one : constantCoeff θ = 1 := C.constantCoeff_taylorVia_theta
    simp [h_zero] at h_one
  have h_eq : d⁄dX _ (d⁄dX _ C.negLogTheta) = .C c + taylorVia ιₚ C.translatedX := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hθ_ne) ?_
    rw [h_second, h_first] at h_ser
    linear_combination h_ser
  -- The constant is read off at `z = 0`, where `x` vanishes.
  have h_const : 2 * coeff 2 C.negLogTheta = c := by
    simpa [coeff_derivative, translatedX, one_add_one_eq_two, mul_comm] using
      congrArg (coeff 0) h_eq
  rw [h_const, h_eq]

/-- The identity `exp (s g(z) - g(δ z)) = exp (s g(z)) θ(δ z)` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_sub_rescale_eq (δ s : ℂ_[p]) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) =
      expSubst (s • C.negLogTheta) * rescale δ (taylorVia ιₚ C.θ) := by
  have h0 : constantCoeff C.negLogTheta = 0 := C.constantCoeff_negLogTheta
  have h_neg : constantCoeff (-C.negLogTheta) = 0 := by rw [map_neg, h0, neg_zero]
  have h_smul : constantCoeff (s • C.negLogTheta) = 0 := by rw [constantCoeff_smul, h0, smul_zero]
  have h_rescale : constantCoeff (rescale δ (-C.negLogTheta)) = 0 := by
    rw [constantCoeff_rescale, h_neg]
  rw [C.taylorVia_theta_eq_expSubst, rescale_subst h_neg, sub_eq_add_neg, ← map_neg]
  exact expSubst_add _ h_smul h_rescale

/-- If `θ(δ z) = θ(z) ^ n u`, then `exp (n g(z) - g(δ z)) = u` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_smul_negLogTheta_sub_rescale_eq {n : ℕ} {δ : ℂ_[p]} {u : ℂ_[p]⟦X⟧}
    (h_rescale : rescale δ (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ n * u) :
    expSubst ((n : ℂ_[p]) • C.negLogTheta - rescale δ C.negLogTheta) = u := by
  have h_inv : expSubst C.negLogTheta * taylorVia ιₚ C.θ = 1 := by
    rw [C.taylorVia_theta_eq_expSubst, expSubst_mul_expSubst_neg_eq_one C.constantCoeff_negLogTheta]
  rw [C.expSubst_sub_rescale_eq, h_rescale,
    expSubst_natCast_smul_eq_pow C.constantCoeff_negLogTheta, ← mul_assoc, ← mul_pow, h_inv,
    one_pow, one_mul]

/-- The coefficient of `z²` in the series of `x = translatedX` in `ℂ_p` is `1`. -/
lemma coeff_two_taylorVia_translatedX : coeff 2 (taylorVia ιₚ C.translatedX) = 1 := by
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 :=
    X_pow_dvd_iff.1 C.X_sq_dvd_taylorVia_translatedX 1 one_lt_two
  -- Compare linear coefficients in `x' = 2 y + a₁ x`.
  have h_two : coeff 2 (taylorVia ιₚ C.translatedX) * 2 = 1 * 2 := by
    simpa only [coeff_derivative, Nat.cast_one, one_add_one_eq_two, two_mul, map_add, coeff_C_mul,
      h1, C.isSeriesGenerator_translatedY.coeff_one, mul_zero, add_zero, one_mul] using
      congrArg (coeff 1) (C.derivative_taylorVia_translatedX ιₚ)
  exact mul_right_cancel₀ two_ne_zero h_two

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the series
`exp (a ā g(z) - g(a z)) = θ(a z) / θ(z) ^ (a ā)` lies in `integralSeriesRing`, the ring `𝒪[[y]]` of
integral series in `y = translatedY`. -/
lemma expSubst_sub_rescale_mem_of_mem_quadInt [PrimeSevenModEight d] {a : ℂ} (ha : a ∈ quadInt d) :
    expSubst (ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta) ∈
      C.integralSeriesRing := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.IsIsogeny C.periodPair a N :=
    exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt ha)
  obtain ⟨v, hv, h_eq⟩ : ∃ v ∈ C.integralSeriesRing,
      rescale (ιₚ a) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ N * v :=
    C.exists_rescale_theta_eq_theta_pow_mul hN
  obtain ⟨-, h_area⟩ := hN
  have h_norm : a * conj a = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne') h_area
  rwa [h_norm, map_natCast, C.expSubst_smul_negLogTheta_sub_rescale_eq h_eq]

variable [PrimeSevenModEight d]

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let
`g = C.negLogTheta` be the series `-log θ` over `ℂ_p` with `g(0) = 0`. Then `exp (s g(X) - g(δ X))`
lies in `C.integralSeriesRing`. This is the ring `𝒪[[y]]` of integral power series in the
`ιₚ`-Taylor series of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. -/
lemma expSubst_sub_rescale_mem {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ normPairClosure d) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) ∈ C.integralSeriesRing := by
  refine C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ s ↦ expSubst (s • C.negLogTheta - rescale δ C.negLogTheta)) ?_
    (fun a ha ↦ C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_pair
  simp only [Function.uncurry_def, C.expSubst_sub_rescale_eq]
  exact ((continuous_expSubst_smul C.constantCoeff_negLogTheta).comp continuous_snd).mul
    ((continuous_rescale _).comp continuous_fst)

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the number `a (ā - a) g''(0) / 2` is
integral in `ℂ_p`: it is the coefficient of `y²` in `exp (a ā g(z) - g(a z)) ∈ 𝒪[[y]]`. Here
`g''(0) / 2` is the second coefficient of `g`. -/
lemma mul_coeff_two_negLogTheta_mem_valRingCp {a : ℂ} (ha : a ∈ quadInt d) :
    ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta ∈ valRingCp p := by
  set f : ℂ_[p]⟦X⟧ := ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta with hf
  have h_zero : constantCoeff f = 0 :=
    constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta _ _
  have h_one : coeff 1 f = 0 := by simp [hf, C.coeff_one_negLogTheta]
  have h_two : coeff 2 f = ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta := by
    simp [hf, mul_sub, sub_mul, sq]
  -- As `f` begins in degree two, `exp f = 1 + f + ⋯` has the terms of `f` in degrees one and two.
  have h_exp_one : coeff 1 (expSubst f) = 0 := by
    rw [expSubst, coeff_one_subst h_zero, h_one, mul_zero]
  have h_exp_two : coeff 2 (expSubst f) = coeff 2 f := by
    simp [expSubst, coeff_two_subst h_zero, h_one, coeff_exp]
  have h_norm : ‖coeff 2 (expSubst f)‖ ≤ 1 :=
    C.isSeriesGenerator_translatedY.norm_coeff_two_le_one
      (C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_exp_one
  -- An element of `valRingCp p` is by definition one of norm at most `1`.
  rwa [h_exp_two, h_two] at h_norm

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `g = -log θ` be
the negative logarithm, with `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of
`C`, read in `ℂ_[p]`. Then, for `√-d = i √d`, the number `ιₚ(√-d) g''(0)` has norm at most `1` in
`ℂ_[p]`; here `g''(0)` is twice the second coefficient of `g`. -/
lemma norm_sqrt_mul_coeff_two_negLogTheta_le_one :
    ‖ιₚ (.I * √d) * (2 * coeff 2 C.negLogTheta)‖ ≤ 1 := by
  -- The difference of the numbers `a (ā - a) g''(0) / 2` at `a = β̄` and `a = β`, with `β` the
  -- generator of the integers of `K`, is `√-d g''(0) / 2`.
  set β : ℂ := quadGen d with hβ
  have h_diff : ιₚ (.I * √d) =
      ιₚ (conj β * (conj (conj β) - conj β)) - ιₚ (β * (conj β - β)) := by
    rw [← map_sub, Complex.conj_conj, hβ, conj_quadGen, quadGen]
    congr 1
    ring
  have h_half : ιₚ (.I * √d) * coeff 2 C.negLogTheta ∈ valRingCp p := by
    rw [h_diff, sub_mul]
    exact sub_mem
      (C.mul_coeff_two_negLogTheta_mem_valRingCp (conj_mem_quadInt quadGen_mem_quadInt))
      (C.mul_coeff_two_negLogTheta_mem_valRingCp quadGen_mem_quadInt)
  -- Multiply by `2`, which is integral.
  rw [mul_left_comm]
  exact mul_mem (ofNat_mem _ 2) h_half

end CMLattice

end New

end NegLogTheta

/-! ## The constant coefficient in one variable -/

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.Fin

namespace New

section LinearForms
variable {R X : Type} [CommRing R] [Fintype X]

/-- The linear form `linearSeries c = ∑ x, c x • X x` has constant term zero, so it can be
substituted into a power series. -/
lemma hasSubst_linearSeries (c : X → R) : PowerSeries.HasSubst (linearSeries c) :=
  .of_constantCoeff_zero (constantCoeff_linearSeries c)

lemma pderiv_linearSeries (c : X → R) (x : X) : _root_.MvPowerSeries.pderiv _ x (linearSeries c) = C (c x) := by
  classical
  simp [linearSeries, pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- The chain rule for a series `g` at a linear form: the partial derivative of `g(c z)` in the
variable `z_x` is `c x` times `g'(c z)`. -/
lemma pderiv_subst_linearSeries (c : X → R) (g : PowerSeries R) (x : X) :
    _root_.MvPowerSeries.pderiv _ x (g.subst (linearSeries c)) =
      c x • (PowerSeries.derivative _ g).subst (linearSeries c) := by
  rw [port_pderiv_powerSeries_subst (constantCoeff_linearSeries c), pderiv_linearSeries,
    smul_eq_C_mul, mul_comm]

/-- Scaling the variables of `g(c z)` scales the coefficients of the linear form. -/
lemma rescale_subst_linearSeries_eq_mul (a c : X → R) (g : PowerSeries R) :
    rescale a (g.subst (linearSeries c)) = g.subst (linearSeries (a * c)) := by
  have ha : HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X R)) := .smul_X a
  have h_linear : (linearSeries c).subst (a • MvPowerSeries.X) = linearSeries (a * c) := by
    simp only [linearSeries, ← coe_substAlgHom ha, map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', Pi.mul_apply, smul_smul, mul_comm]
  rw [rescale_eq_subst, PowerSeries.subst_def,
    subst_comp_subst_apply (hasSubst_linearSeries c).const ha, h_linear, PowerSeries.subst_def]

end LinearForms

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

lemma smul_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) :
    c • H ∈ C.multiSeriesRing μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C.C_mem_multiSeriesRing hc) hH

/-- Substituting the series `y(μ_i z)`, for `y = translatedY`, into a series `G` does not change its
constant term. -/
lemma constantCoeff_subst_translatedY_subst (μ : I → X → ℂ_[p]) (G : MvPowerSeries I ℂ_[p]) :
    constantCoeff (G.subst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
      constantCoeff G := by
  have hy := C.hasSubst_translatedY_subst μ
  -- The series `G` minus its constant term stays without constant term after the substitution.
  have h_sub : constantCoeff ((G - .C (constantCoeff G)).subst
      fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = 0 :=
    constantCoeff_subst_eq_zero hy
      (fun i : I ↦ C.constantCoeff_translatedY_subst_linearSeries (μ i)) (by simp)
  rwa [subst_sub hy, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub

lemma norm_constantCoeff_le_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ) :
    ‖constantCoeff H‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [constantCoeff_subst_translatedY_subst, constantCoeff_map]
  exact (constantCoeff G).2

variable {C}

/-- An element `v` of `𝒪[[y]]` (the ring `integralSeriesRing` of the lattice), taken at the linear
form `μ_i z` (`linearSeries (μ i)`), lies in the ring `𝒪[[y(μ_j z)]]` of all the forms. The
hypothesis `PrimeSevenModEight d` says that `d` is a prime that is 7 modulo 8. -/
lemma subst_mem_multiSeriesRing (μ : I → X → ℂ_[p]) [PrimeSevenModEight d] {v : PowerSeries ℂ_[p]}
    (hv : v ∈ C.integralSeriesRing) (i : I) :
    v.subst (linearSeries (μ i)) ∈ C.multiSeriesRing μ := by
  -- If `v = g(y)` with `g` integral, then `v(μ i)` is `g(X i)` evaluated at the series `y(μ j)`.
  obtain ⟨g, rfl⟩ : ∃ g : PowerSeries (valRingCp p),
      v = PowerSeries.subst (taylorVia ιₚ C.translatedY) (seriesToCp g) :=
    ((C.isSeriesGenerator_translatedY (p := p)).mem_iff v).1 hv
  set ys : I → MvPowerSeries X ℂ_[p] :=
    fun j ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ j))
  have h_ys : HasSubst ys := C.hasSubst_translatedY_subst μ
  have h_eval (f : PowerSeries ℂ_[p]) :
      (f.subst (MvPowerSeries.X i : MvPowerSeries I ℂ_[p])).subst ys = f.subst (ys i) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      subst_comp_subst_apply (PowerSeries.HasSubst.X i).const h_ys, subst_X h_ys]
  have h_map : seriesToCp (PowerSeries.subst (MvPowerSeries.X i) g) =
      PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries I ℂ_[p]) (seriesToCp g) := by
    rw [PowerSeries.map_subst (.X i), map_X]
    rfl
  refine C.mem_multiSeriesRing_iff.2 ⟨PowerSeries.subst (.X i) g, ?_⟩
  rw [h_map, h_eval, PowerSeries.subst_comp_subst_apply
    (.of_constantCoeff_zero' C.isSeriesGenerator_translatedY.constantCoeff_eq_zero)
    (hasSubst_linearSeries (μ i))]

end CMLattice

end New

end EulerAdditionFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.FormalParameter
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The formal parameter

Let `d ≡ 7` mod `8` be a prime and `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`. Let `p` be a prime, `ιₚ : ℂ →+* ℂ_[p]` a fixed embedding and `𝒪` the valuation ring of
`ℂ_[p]`. Power series are in the variable `z`, which is `X` in the code; so the formal parameter is
written `T`.

* `New.CMLattice.isSeriesGenerator_formalParam`: the part `T` of `y` in degrees `≡ 1` mod `q - 1`
  generates `𝒪[[y]]`.
* `New.CMLattice.exists_scaled_formalParam`: for some `ϖ` of valuation `ρ_p` the series
  `Y = T(ϖ z) / ϖ` is integral, and `Y - Y ^ q ≡ z`, `Y ≡ ∑ z ^ q ^ j` mod `π_p`. The proof writes
  `T(π_p z) = π_p T + b₁ T ^ q + ⋯` with a unit `b₁` and takes `ϖ ^ (q - 1) = -π_p / b₁`.
* `New.CMLattice.rescale_mem_range_seriesToCp`, `New.CMLattice.norm_coeff_le_one_of_lt`: for
  `g ∈ 𝒪[[y]]` the series `g(ϖ z)` is integral, and `g` is integral in the degrees below `q`.

## Notation

* `q = primeNorm d p` is the norm of a prime of `K` above `p`.
* `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise; `piPrimeInt d` is its image in `𝒪`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of the coordinate function
  `C.translatedY`, moved to `ℂ_[p]` by the embedding `ιₚ`.
* `𝒪[[y]] = C.integralSeriesRing` is the ring of the series `g(y)` with `g` a series over `𝒪`.
* `ρ_p = varpiValuation d p` is the valuation of `π_p` divided by `q - 1`.

## Relation to the literature

Known result: multiplication by `π_p` on the formal group of a curve with complex multiplication is
an endomorphism in the sense of Lubin and Tate. That `b₁` is a unit follows from the bound for the
height of the formal group (`New.CMLattice.insepDegree_piPrime_le`), and the scaling is an
elementary consequence. Lubin–Tate, Formal complex multiplication in local fields.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsLocalRing

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]

/-- The number `π_p` (`√-d` if `p = d`, and `p` otherwise) is not a unit of the valuation ring of
`ℂ_[p]`. -/
lemma not_isUnit_piPrimeInt : ¬IsUnit (piPrimeInt d : valRingCp p) := by
  rw [isUnit_integer_iff_norm_eq_one, coe_piPrimeInt]
  exact (norm_piPrime_lt_one d).ne

/-- If `ϖ ^ (q - 1) = π_p u` with `q = primeNorm d p`, `π_p = piPrimeInt d` and `u` a unit of the
valuation ring of `ℂ_[p]`, then `ϖ` has valuation `ρ_p = varpiValuation d p`. -/
lemma norm_eq_rpow_neg_varpiValuation_of_pow_eq {ϖ : ℂ_[p]} {u : valRingCp p} (hu : IsUnit u)
    (hϖ : ϖ ^ (primeNorm d p - 1) = (piPrimeInt d * u : valRingCp p)) :
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne (primeNorm d p - 1))]
  simp [← norm_piPrime_eq_rpow_pow, ← norm_pow, hϖ, isUnit_integer_iff_norm_eq_one.1 hu,
    coe_piPrimeInt]

namespace CMLattice
variable (C : CMLattice d)

/-- Let `q = primeNorm d p`, which is `p²` if `(p/d) = -1` and `p` otherwise, and let
`g = C.negLogTheta` be the series `-log θ` with `g(0) = 0`, that is, minus the logarithm of the
Taylor series at `0` of the theta function `C.θ` of the lattice `C`, read in `ℂ_[p]`. If
`ζ ^ (q - 1) = 1`, then `exp (ζ⁻¹ ^ (p + 1) g(ζ X) - g(X))` lies in `C.integralSeriesRing`. That
ring is `𝒪[[y]]`, the integral power series in the `p`-adic Taylor series `y` of `C.translatedY`. -/
lemma expSubst_rescale_sub_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    expSubst (ζ⁻¹ ^ (p + 1) • rescale ζ C.negLogTheta - C.negLogTheta) ∈ C.integralSeriesRing := by
  -- Take the pair `(ζ⁻¹, ζ ^ (-p - 1))`, then replace `z` by `ζ z`.
  have hζ₀ : ζ ≠ 0 := ne_zero_pow (NeZero.ne _) (hζ.trans_ne one_ne_zero)
  set f : ℂ_[p]⟦X⟧ := ζ⁻¹ ^ (p + 1) • C.negLogTheta - rescale ζ⁻¹ C.negLogTheta with hf
  have h_inv : expSubst f ∈ C.integralSeriesRing :=
    C.expSubst_sub_rescale_mem (mem_normPairClosure_of_pow_eq_one (by rw [inv_pow, hζ, inv_one]))
  have h_rescale : rescale ζ (expSubst f) ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_pow_eq_one hζ) h_inv
  have h_eq : rescale ζ f = ζ⁻¹ ^ (p + 1) • rescale ζ C.negLogTheta - C.negLogTheta := by
    simp [hf, rescale_smul, rescale_rescale, inv_mul_cancel₀ hζ₀, rescale_one]
  rwa [rescale_subst (by simp [hf, constantCoeff_rescale, constantCoeff_negLogTheta]), h_eq]
    at h_rescale

lemma constantCoeff_formalParam : constantCoeff (C.formalParam : ℂ_[p]⟦X⟧) = 0 :=
  C.isSeriesGenerator_formalParam.constantCoeff_eq_zero

/-- Let `y` be the `p`-adic Taylor series of `C.translatedY`, let `q = primeNorm d p`, and let
`T = C.formalParam` be the part of `y` in degrees `≡ 1` mod `q - 1`. A series `f` over `ℂ_[p]` lies
in `𝒪[[y]] = C.integralSeriesRing` if and only if `f = g(T)` for some power series `g` with
coefficients in the valuation ring `valRingCp p`. -/
lemma mem_integralSeriesRing_iff_exists_subst_formalParam {f : ℂ_[p]⟦X⟧} :
    f ∈ C.integralSeriesRing ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst C.formalParam (seriesToCp g) :=
  C.isSeriesGenerator_formalParam.mem_iff f

/-- Taking the part of a series in degrees `≡ r` mod `q - 1`, where `q = primeNorm d p`, commutes
with the substitution of the formal parameter. -/
lemma congruencePart_subst_formalParam (r : ℕ) (f : ℂ_[p]⟦X⟧) :
    congruencePart (primeNorm d p - 1) r (f.subst C.formalParam) =
      (congruencePart (primeNorm d p - 1) r f).subst C.formalParam :=
  congruencePart_subst C.constantCoeff_formalParam (congruencePart_congruencePart _) r f

/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime with fixed `p`-adic place `ιₚ`, `q = primeNorm d p`
(`p²` if `(p/d) = -1`, else `p`), `π = piPrime d p` (`√-d` if `p = d`, else `p`; `piPrimeInt d` is
`ιₚ π` in the valuation ring of `ℂ_[p]`), and `T = C.formalParam` the part in degrees `≡ 1` mod
`q - 1` of the `p`-adic Taylor series of `C.translatedY`. If `T(π z) = g(T)` with `g = π z + ⋯` an
integral series (`seriesToCp g` as a series over `ℂ_[p]`) supported in degrees `1 + i (q - 1)`, then
the coefficient of `z ^ q` in `g` is a unit. -/
lemma isUnit_coeff_primeNorm_of_rescale_formalParam_eq {g : (valRingCp p)⟦X⟧}
    (hg : rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g))
    (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1))
    (hg₁ : coeff 1 g = piPrimeInt d) : IsUnit (coeff (primeNorm d p) g) := by
  -- The order of `g` modulo the maximal ideal is `C.insepDegree π ≤ q`, computed with `T` in place
  -- of `y`. If the coefficient were not a unit, this order would exceed `q`.
  by_contra hb₁
  have hq : 1 < primeNorm d p := one_lt_primeNorm d p
  have hT_mem := (C.isSeriesGenerator_formalParam (p := p)).generator_mem
  have hT_order : C.reducedOrder (C.formalParam : ℂ_[p]⟦X⟧) = 1 :=
    C.reducedOrder_eq_one hT_mem C.constantCoeff_formalParam (by simp [coeff_one_formalParam])
  have h_order : (g.map (residue (valRingCp p))).order = C.insepDegree (piPrime d p) := calc
    _ = C.reducedOrder (rescale (ιₚ (piPrime d p)) C.formalParam) := by
      rw [hg, C.reducedOrder_subst hT_mem C.constantCoeff_formalParam, hT_order, mul_one]
    _ = _ := by rw [C.reducedOrder_rescale (piPrime_mem_quadInt d) hT_mem, hT_order, one_mul]
  have h_lt : (primeNorm d p + 1 : ℕ) ≤ (g.map (residue (valRingCp p))).order := by
    refine nat_le_order _ _ fun n hn ↦ ?_
    rw [coeff_map, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro h_unit
    obtain ⟨i, rfl⟩ := h_degree n h_unit.ne_zero
    rcases i with _ | _ | i
    · rw [zero_mul, add_zero, hg₁] at h_unit
      exact not_isUnit_piPrimeInt h_unit
    · rw [zero_add, one_mul, Nat.add_sub_cancel' hq.le] at h_unit
      exact hb₁ h_unit
    · rw [add_mul, add_mul] at hn
      omega
  exact Nat.not_succ_le_self _
    (mod_cast h_lt.trans (h_order.trans_le C.insepDegree_piPrime_le) :
      primeNorm d p + 1 ≤ primeNorm d p)

/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime with fixed `p`-adic place `ιₚ`, `q = primeNorm d p`
(`p²` if `(p/d) = -1`, else `p`), `π = piPrime d p` (`√-d` if `p = d`, else `p`; `piPrimeInt d` is
`ιₚ π` in the valuation ring of `ℂ_[p]`), and `T = C.formalParam` the part in degrees `≡ 1` mod
`q - 1` of the `p`-adic Taylor series of `C.translatedY`. Then `T(π z) = g(T)` for an integral
series `g = π z + b₁ z ^ q + ∑_{i ≥ 2} bᵢ z ^ (1 + i (q - 1))` (`seriesToCp g` as a series over
`ℂ_[p]`) with `b₁` a unit. -/
lemma exists_rescale_piPrime_formalParam_eq : ∃ g : (valRingCp p)⟦X⟧,
    rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g) ∧
    (∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1)) ∧
    coeff 1 g = piPrimeInt d ∧
    IsUnit (coeff (primeNorm d p) g) := by
  have hT := C.isSeriesGenerator_formalParam (p := p)
  have h_mem : rescale (ιₚ (piPrime d p)) C.formalParam ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_mem_quadInt (piPrime_mem_quadInt d)) hT.generator_mem
  obtain ⟨g, hg⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 h_mem
  have h_part : congruencePart (primeNorm d p - 1) 1 (seriesToCp g) = seriesToCp g := by
    apply hT.subst_injective
    rw [← congruencePart_subst_formalParam, ← hg, congruencePart_rescale, formalParam,
      congruencePart_congruencePart]
  have hg₀ : coeff 0 g = 0 := by
    simpa [constantCoeff_rescale, constantCoeff_subst_eq C.constantCoeff_formalParam,
      constantCoeff_formalParam, constantCoeff_seriesToCp] using (congrArg constantCoeff hg).symm
  have hg₁ : coeff 1 g = piPrimeInt d := by
    simpa [← Subtype.coe_inj, coe_piPrimeInt, coeff_seriesToCp, coeff_rescale,
      coeff_one_subst C.constantCoeff_formalParam, coeff_one_formalParam]
      using (congrArg (coeff 1) hg).symm
  have h_degree (n : ℕ) (hn : coeff n g ≠ 0) : ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1) := by
    have h_mod : n ≡ 1 [MOD primeNorm d p - 1] := by
      by_contra h_mod
      refine hn ?_
      rw [← ZeroMemClass.coe_eq_zero, ← coeff_seriesToCp, ← h_part, coeff_congruencePart,
        ite_eq_right h_mod]
    have h_pos : 1 ≤ n := Nat.pos_of_ne_zero fun hn₀ ↦ hn (by rw [hn₀, hg₀])
    exact ((Nat.modEq_iff_exists_eq_add h_pos).1 h_mod.symm).imp fun i hi ↦ by simp [hi, mul_comm]
  exact ⟨g, hg, h_degree, hg₁, C.isUnit_coeff_primeNorm_of_rescale_formalParam_eq hg h_degree hg₁⟩

open scoped _root_.Classical in
/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime, and `ιₚ : ℂ → ℂ_p` the fixed `p`-adic place. Let
`q = primeNorm d p` (`p²` if `(p/d) = -1`, else `p`), and let `T = C.formalParam` be the part in
degrees `≡ 1` mod `q - 1` of the `p`-adic Taylor series of `C.translatedY`. There is `ϖ ∈ ℂ_[p]`
with `‖ϖ‖ = p ^ (-ρ_p)`, where `ρ_p = varpiValuation d p` is `1/(p-1)`, `1/(p²-1)`, `1/(2p-2)` for
`p` split, inert, ramified in `ℚ(√-d)`, such that `Y = T(ϖ z) / ϖ` is integral (`seriesToCp Y` is
`Y` as a series over `ℂ_[p]`), and `Y - Y ^ q ≡ z` and `Y ≡ ∑_{j ≥ 0} z ^ q ^ j` modulo
`piPrimeInt d = ιₚ π_p`, where `π_p` is `√-d` if `p = d` and `p` otherwise. -/
lemma exists_scaled_formalParam : ∃ (ϖ : ℂ_[p]) (Y : (valRingCp p)⟦X⟧),
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) ∧
    rescale ϖ C.formalParam = ϖ • seriesToCp Y ∧
    PowerSeries.C (piPrimeInt d) ∣ Y - Y ^ primeNorm d p - X ∧
    ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0 := by
  have hT₀ := C.constantCoeff_formalParam (p := p)
  have hq : 1 + (primeNorm d p - 1) = primeNorm d p :=
    Nat.add_sub_cancel' (one_lt_primeNorm d p).le
  -- Write `T(π z) = g(T)` with `g = π z + b₁ z ^ q + ⋯` and take `ϖ ^ (q - 1) = -π / b₁`.
  obtain ⟨g, hg, h_degree, hg₁, b₁, hb₁⟩ := C.exists_rescale_piPrime_formalParam_eq (p := p)
  set π : valRingCp p := piPrimeInt d
  have hπ : (π : ℂ_[p]) = ιₚ (piPrime d p) := coe_piPrimeInt d
  have hπ₀ : π ≠ 0 := by simp [← ZeroMemClass.coe_eq_zero, hπ, piPrime_ne_zero]
  have hπ_norm : ‖(π : ℂ_[p])‖ < 1 := by simpa only [hπ] using norm_piPrime_lt_one d
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : ℂ_[p], ϖ ^ (primeNorm d p - 1) = (π * -b₁⁻¹ : valRingCp p) :=
    IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos (primeNorm d p - 1))
  have hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) :=
    norm_eq_rpow_neg_varpiValuation_of_pow_eq b₁⁻¹.isUnit.neg hϖ
  have hϖ₀ : ϖ ≠ 0 :=
    norm_pos_iff.1 (hϖ_norm.trans_gt (Real.rpow_pos_of_pos (mod_cast NeZero.pos p) _))
  obtain ⟨E, hE, h_scaled⟩ : ∃ E : (valRingCp p)⟦X⟧, X ^ 2 ∣ E ∧ rescale ϖ (seriesToCp g) =
      (ϖ * π) • seriesToCp (X - X ^ (1 + (primeNorm d p - 1)) + .C π * E) :=
    exists_rescale_eq_smul_X_sub_X_pow (NeZero.ne _) hπ₀ h_degree hg₁ (by rw [hq, hb₁]) hϖ
  rw [hq] at h_scaled
  -- The series `Y' = T(ϖ z) / ϖ` satisfies `Y'(π z) / π = Y' - Y' ^ q + π E(Y')`.
  set Y' : ℂ_[p]⟦X⟧ := ϖ⁻¹ • rescale ϖ C.formalParam with hY'
  have hY'₀ : constantCoeff Y' = 0 := by simp [hY', constantCoeff_rescale, hT₀]
  have hY'₁ : coeff 1 Y' = 1 := by simp [hY', coeff_rescale, coeff_one_formalParam, hϖ₀]
  have hTY : rescale ϖ C.formalParam = ϖ • Y' := (smul_inv_smul₀ hϖ₀ _).symm
  have h_eq : rescale (π : ℂ_[p]) Y' =
      (π : ℂ_[p]) • subst Y' (seriesToCp (X - X ^ primeNorm d p + .C π * E)) := by
    have hY'_subst : HasSubst Y' := .of_constantCoeff_zero' hY'₀
    calc rescale (π : ℂ_[p]) Y' = ϖ⁻¹ • rescale ϖ (rescale (π : ℂ_[p]) C.formalParam) := by
          rw [hY', rescale_smul, rescale_rescale, rescale_rescale, mul_comm]
      _ = ϖ⁻¹ • subst Y' (rescale ϖ (seriesToCp g)) := by
          rw [subst_rescale_eq_subst_smul Y' hY'_subst, ← hTY, ← rescale_subst hT₀, ← hg, hπ]
      _ = _ := by rw [h_scaled, subst_smul hY'_subst, mul_smul, inv_smul_smul₀ hϖ₀]
  obtain ⟨Y, hY, h_dvd⟩ : ∃ Y : (valRingCp p)⟦X⟧,
      seriesToCp Y = Y' ∧ .C π ∣ Y - Y ^ primeNorm d p - X :=
    exists_seriesToCp_eq_of_rescale_eq hπ₀ hπ_norm (one_lt_primeNorm d p) hE hY'₀ hY'₁ h_eq
  have hY₀ : constantCoeff Y = 0 := by simpa [← hY, constantCoeff_seriesToCp] using hY'₀
  refine ⟨ϖ, Y, hϖ_norm, by rw [hTY, hY], h_dvd, ?_⟩
  obtain ⟨e, he, hqe⟩ := exists_primeNorm_eq_pow d p
  rw [hqe] at h_dvd ⊢
  exact dvd_coeff_sub_of_C_dvd_sub_pow_sub_X not_isUnit_piPrimeInt (piPrimeInt_dvd_natCast d) he hY₀
    h_dvd

/-- Let `d` be a prime `≡ 7 mod 8` and `p` a prime with fixed `p`-adic place `ιₚ : ℂ → ℂ_p`. Suppose
`g` is an integral power series in `y`, the `p`-adic Taylor series of `C.translatedY` (that is,
`g ∈ C.integralSeriesRing`). Suppose also `‖ϖ‖ ≤ p ^ (-ρ_p)`, with `ρ_p = varpiValuation d p` equal
to `1/(p-1)`, `1/(p²-1)`, `1/(2p-2)` for `p` split, inert, ramified in `ℚ(√-d)`. Then `g(ϖ z)` has
integral coefficients (it lies in the range of `seriesToCp`). -/
lemma rescale_mem_range_seriesToCp {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ (p : ℝ) ^ (-varpiValuation d p))
    {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) : rescale ϖ g ∈ seriesToCp.range := by
  obtain ⟨ϖ₀, Y, hϖ₀ : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation d p),
    hY : rescale ϖ₀ C.formalParam = ϖ₀ • seriesToCp Y, -, -⟩ := C.exists_scaled_formalParam
  have h_le : (p : ℝ) ^ (-varpiValuation d p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (mod_cast (Fact.out : p.Prime).one_le) (neg_nonpos.2 (varpiValuation_nonneg d p))
  obtain ⟨f, rfl⟩ : ∃ f : (valRingCp p)⟦X⟧, g = subst C.formalParam (seriesToCp f) :=
    C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hg
  -- `g(ϖ₀ z)` is an integral series in `ϖ₀ Y`.
  have h_scaled (n : ℕ) : ‖coeff n (rescale ϖ₀ (subst C.formalParam (seriesToCp f)))‖ ≤ 1 := by
    have h_mem : rescale ϖ₀ C.formalParam ∈ integralBelow p (n + 1) := by
      refine mem_integralBelow.2 fun k _ ↦ ?_
      rw [hY, coeff_smul, norm_smul, hϖ₀, coeff_seriesToCp]
      exact (mul_le_of_le_one_left (norm_nonneg _) h_le).trans (coeff k Y).property
    rw [rescale_subst C.constantCoeff_formalParam]
    exact mem_integralBelow.1 (subst_seriesToCp_mem_integralBelow
      (by simp [constantCoeff_rescale, constantCoeff_formalParam]) h_mem f) n n.lt_succ_self
  refine mem_range_seriesToCp.2 fun n ↦ le_trans ?_ (h_scaled n)
  simp only [coeff_rescale, norm_mul, norm_pow, hϖ₀]
  gcongr

/-- If `g` is an integral series in `y`, the `p`-adic Taylor series of `C.translatedY` (that is,
`g ∈ C.integralSeriesRing`), then its coefficients in degrees below `q = primeNorm d p` are
integral. -/
lemma norm_coeff_le_one_of_lt {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) {n : ℕ}
    (hn : n < primeNorm d p) : ‖coeff n g‖ ≤ 1 := by
  -- `g` is an integral series in the formal parameter `T = z + O(z ^ q)`.
  obtain ⟨f, rfl⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hg
  have h_mem : C.formalParam ∈ integralBelow p (primeNorm d p) := by
    refine mem_integralBelow.2 fun k hk ↦ ?_
    rcases k with _ | _ | k
    · simp [constantCoeff_formalParam]
    · simp [coeff_one_formalParam]
    · have h_mod : ¬k + 2 ≡ 1 [MOD primeNorm d p - 1] := fun h_mod ↦ by
        have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h_mod.symm)
        omega
      simp [formalParam, coeff_congruencePart, h_mod]
  exact mem_integralBelow.1
    (subst_seriesToCp_mem_integralBelow C.constantCoeff_formalParam h_mem f) n hn

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.WeilAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-!
## The real Weil action of a pair and the kernel property

Real points `(x, y)` of a pair of unitary groups of signs `s`, `s'` act on the Fock space of
`Hom(S, T)`.

* `New.realPairWeil_polyVector`: block diagonal points (`New.blockDiagAlg`) act on the vector
  `New.Fock.polyVector _ P` of a polynomial `P` by a substitution and a character.
* `New.realPairWeil_vacVector`: they act on the vacuum by that character.
-/

section PairReal

section

variable {E : Type} [Field E] [NumberField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (γ γ' : NumberField.InfinitePlace E → ℤ)

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.AutChar

/-- The principal minor of `y` on the indices of sign `σ` is the determinant of the diagonal block
of `y` for `σ` in the partition of the indices by sign. -/
lemma principalMinor_eq_det_toSquareBlock {ι : Type} [Fintype ι] [DecidableEq ι]
    (y : Matrix ι ι ℂ) (ε : ι → ℤˣ) (σ : ℤˣ) :
    principalMinor y (ε · = σ) = (y.toSquareBlock ε σ).det := rfl

/-- Let the isometry `u` of signs `s` be block diagonal for the partition of the indices by sign
(it lies in `New.blockDiagAlg s`, the matrices that commute with the sign matrix). Then its
determinant is the product, over the signs `σ`, of its principal minors on the indices of
sign `σ`. -/
lemma det_eq_prod_principalMinor {u : USign s}
    (hu : (u : Matrix n n ℂ) ∈ blockDiagAlg s) :
    (u : Matrix n n ℂ).det = ∏ σ : ℤˣ, principalMinor u (s · = σ) := by
  -- `u` is block diagonal, hence block triangular, for the partition of the indices by sign.
  have h_tri : BlockTriangular (u : Matrix n n ℂ) s :=
    fun i j h_lt ↦ mem_blockDiagAlg.mp hu i j h_lt.ne'
  simp only [h_tri.det_fintype, principalMinor_eq_det_toSquareBlock]

/-- For a block diagonal isometry `u = diag(γ, z)` of the form with signs `ε` (`z` is the block on
the negative coordinates), the multiplier of the real Weil representation is `det z⁻¹`. -/
lemma Fock.realMultiplier_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) :
    realMultiplier u = (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ := by
  -- The multiplier is the negative minor of `u⁻¹`, and minors of block diagonal matrices multiply.
  have h_mul : principalMinor ((↑u⁻¹ : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ)) (fun i : ι ↦ ε i = -1) =
      principalMinor (↑u⁻¹ : Matrix ι ι ℂ) (fun i : ι ↦ ε i = -1) *
        principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1 :=
    principalMinor_mul fun i j k _ hj hk ↦
      .inr (mem_blockDiagAlg.1 hu j k fun h_sign ↦ hj (h_sign.trans hk))
  rw [show (↑u⁻¹ : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ) = 1 from u.val.inv_mul,
    principalMinor_one] at h_mul
  rw [realMultiplier, ← U.principalMinor_coe_inv]
  exact eq_inv_of_mul_eq_one_left h_mul.symm

/-- A block diagonal isometry is a unitary matrix, so it preserves the Gaussian `realVac`, which
depends on `y` only through `star y ⬝ᵥ y`. -/
lemma Fock.realVac_mulVec_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) (y : ι → ℂ) :
    realVac ((u : Matrix ι ι ℂ) *ᵥ y) = realVac y := by
  have h_unitary : (u : Matrix ι ι ℂ)ᴴ * 1 * (u : Matrix ι ι ℂ) = 1 := mem_maxCompactU.2 hu
  rw [mul_one] at h_unitary
  rw [realVac, realVac, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h_unitary, vecMul_one]

/-- Let `u = diag(γ, z)` be a block diagonal isometry of the form with signs `ε`, with `γ` on the
positive and `z` on the negative coordinates. The real Weil representation of `u` acts on the Fock
vector `polyVector ε P` of a polynomial `P` by `det z⁻¹` times the substitution
`X i ↦ ∑ j, γ j i • X j` on the positive and `X i ↦ ∑ j, z⁻¹ i j • X j` on the negative variables.
This is the standard action of the maximal compact subgroup of `U(p, q)` in the Fock model (Folland,
*Harmonic Analysis in Phase Space*). -/
lemma Fock.realWeil_polyVector_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) (P : MvPolynomial ι ℂ) :
    realWeil u (polyVector ε P) =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ •
        polyVector ε (aeval (fun i : ι ↦ ∑ j : ι,
          (if ε i = 1 then (u : Matrix ι ι ℂ) j i else (↑u⁻¹ : Matrix ι ι ℂ) i j) • X j) P) := by
  -- The isometry `u` preserves the Gaussian, so it acts by its multiplier times the substitution
  -- `y ↦ u⁻¹ y`; compare the values at `y`.
  let A (i j : ι) : ℂ := if ε i = 1 then (u : Matrix ι ι ℂ) j i else (↑u⁻¹ : Matrix ι ι ℂ) i j
  have h_inv : (↑u⁻¹ : Matrix ι ι ℂ) = (u : Matrix ι ι ℂ)ᴴ :=
    (Matrix.coe_units_inv u.val).trans (maxCompactU.coe_inv ⟨u, mem_maxCompactU.2 hu⟩)
  have h_gauss (y : ι → ℂ) : realVac (u • y) = realVac y :=
    realVac_mulVec_of_mem_blockDiagAlg hu y
  -- The coordinate of `u⁻¹ y` is conjugated at a positive index, where `conj uᴴ = uᵀ`.
  have h_coord (y : ι → ℂ) (i : ι) :
      holomorphicCoord ε (u⁻¹ • y) i = ∑ j : ι, A i j * holomorphicCoord ε y j := by
    have h_term (j : ι) : A i j * holomorphicCoord ε y j =
        if ε i = 1 then star ((↑u⁻¹ : Matrix ι ι ℂ) i j * y j)
        else (↑u⁻¹ : Matrix ι ι ℂ) i j * y j := by
      simp only [A, h_inv]
      by_cases h_sign : ε j = ε i
      · by_cases hi : ε i = 1 <;> simp [holomorphicCoord_eq, h_sign, hi]
      · simp [mem_blockDiagAlg.1 hu j i h_sign]
    have h_smul : (u⁻¹ • y) i = ∑ j : ι, (↑u⁻¹ : Matrix ι ι ℂ) i j * y j := rfl
    simp only [h_term, Finset.sum_ite_irrel, ← star_sum, ← h_smul]
    simp only [holomorphicCoord_eq, Pi.star_apply]
  have h_value (y : ι → ℂ) : polyVector ε P (u⁻¹ • y) =
      polyVector ε (aeval (fun i : ι ↦ ∑ j : ι, A i j • X j) P) y := by
    rw [polyVector_apply, polyVector_apply, ← h_gauss (u⁻¹ • y), smul_inv_smul, funext (h_coord y),
      ← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
    simp only [map_sum, map_smul, aeval_X, smul_eq_mul]
  have h_delta : (realAction ε).Δ u = realMultiplier u := rfl
  ext y
  rw [weilRep_apply_of_vacuum_smul _ _ _ h_gauss, h_delta, Heisenberg.IsVacuum.smul_apply,
    ← realMultiplier_of_mem_blockDiagAlg hu, h_value]

/-- The Kronecker product of matrices that are block diagonal for the signs `s'` and `s` is block
diagonal for the product signs `New.homSigns s s'`. -/
lemma kronecker_mem_blockDiagAlg {A : Matrix n' n' ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ blockDiagAlg s') (hB : B ∈ blockDiagAlg s) :
    A ⊗ₖ B ∈ blockDiagAlg (homSigns s s') := by
  refine mem_blockDiagAlg.2 fun ⟨a, b⟩ ⟨i, j⟩ h_sign ↦ ?_
  by_cases h_row : s' a = s' i
  · have h_col : s b ≠ s j := fun h_col ↦ h_sign (by simp [pairSign, h_row, h_col])
    simp [mem_blockDiagAlg.1 hB b j h_col]
  · simp [mem_blockDiagAlg.1 hA a i h_row]

/-- The maximal compact subgroups act by a substitution and the character of the vacuum. Let `x`,
`y` be block diagonal for the signs `s`, `s'` of signatures `(p, q)`, `(p', q')`. The scalar
is the product over the places of
`(det y⁺) ^ (γ - q) (det y⁻) ^ (γ - p) (det x⁺) ^ (q' - γ') (det x⁻) ^ (p' - γ')`.
At each place, the variable `X a b` goes to `∑ y i a * x⁻¹ b j * X i j` if `s' a = s b`, and to
`∑ y⁻¹ a i * x j b * X i j` otherwise, with the sums over the variables of that place.

A special case of the standard action of the maximal compact subgroup in the Bargmann–Fock model,
for a unitary dual pair. -/
lemma realPairWeil_polyVector {x : GInf E s} {y : GInf E s'}
    (hx : ∀ w : NumberField.InfinitePlace E, (x w : Matrix n n ℂ) ∈ blockDiagAlg s)
    (hy : ∀ w : NumberField.InfinitePlace E, (y w : Matrix n' n' ℂ) ∈ blockDiagAlg s')
    (P : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ) :
    realPairWeil γ γ' (x, y) (polyVector (realSigns E (homSigns s s')) P) =
      -- the character of the vacuum
      (∏ w : NumberField.InfinitePlace E, ∏ σ ∈ ({1, -1} : Finset ℤˣ),
        principalMinor (y w) (s' · = σ) ^ (γ w - Nat.card {i : n // s i = -σ}) *
          principalMinor (x w) (s · = σ) ^ (Nat.card {i : n' // s' i = -σ} - γ' w)) •
      -- the linear substitution of the variables
      polyVector (realSigns E (homSigns s s'))
        (aeval (fun ((w, a, b) : NumberField.InfinitePlace E × n' × n) ↦ ∑ i : n', ∑ j : n,
          (if s' a = s b then (y w : Matrix n' n' ℂ) i a * (↑(x w)⁻¹ : Matrix n n ℂ) b j
            else (↑(y w)⁻¹ : Matrix n' n' ℂ) a i * (x w : Matrix n n ℂ) j b) • X (w, i, j)) P) := by
  -- The point `pairHomInf (x, y)` is block diagonal, so it acts by its multiplier times a
  -- substitution (`realWeil_polyVector_of_mem_blockDiagAlg`). Compute both from `x` and `y`.
  have h_place (w : NumberField.InfinitePlace E) :
      (y w : Matrix n' n' ℂ) ⊗ₖ (x w : Matrix n n ℂ)⁻¹ᵀ ∈ blockDiagAlg (homSigns s s') :=
    kronecker_mem_blockDiagAlg (hy w) (mem_blockDiagAlg.2 fun i j h_sign ↦
      mem_blockDiagAlg.1 (blockDiagAlg.inv_mem (hx w)) j i h_sign.symm)
  have h_mem : ↑(pairHomInf (x, y)) ∈ blockDiagAlg (realSigns E (homSigns s s')) := by
    refine mem_blockDiagAlg.2 fun ⟨w, c⟩ ⟨w', c'⟩ h_sign ↦ ?_
    have h_zero : ((y w : Matrix n' n' ℂ) ⊗ₖ (x w : Matrix n n ℂ)⁻¹ᵀ) c c' = 0 :=
      mem_blockDiagAlg.1 (h_place w) c c' h_sign
    simpa [pairHomInf, pairHom, blockDiagonal_apply] using fun _ ↦ mul_eq_zero.1 h_zero
  -- `realMultiplier` is the negative minor of `(y ⊗ₖ x⁻¹ᵀ)⁻¹`, that of `1 ⊗ₖ xᵀ` divided by that of
  -- `y ⊗ₖ 1`.
  have hΔ (w : NumberField.InfinitePlace E) : realMultiplier (pairHom s' s (x w, y w)) =
      principalMinor (x w) (s · = -1) ^ card {i : n' // s' i = 1} *
        principalMinor (x w) (s · = 1) ^ card {i : n' // s' i = -1} /
        (principalMinor (y w) (s' · = -1) ^ card {i : n // s i = 1} *
          principalMinor (y w) (s' · = 1) ^ card {i : n // s i = -1}) := by
    have hy_mem : (y w : Matrix n' n' ℂ) ⊗ₖ 1 ∈ blockDiagAlg (homSigns s s') :=
      kronecker_mem_blockDiagAlg (hy w) (one_mem _)
    have hy_ne : principalMinor ((y w : Matrix n' n' ℂ) ⊗ₖ 1) (homSigns s s' · = -1) ≠ 0 := by
      simpa [pairHom] using U.principalMinor_sign_ne_zero (-1) (pairHom s' s (1, y w))
    have h_split (M : Matrix (n' × n) (n' × n) ℂ) :
        principalMinor (M * (y w : Matrix n' n' ℂ) ⊗ₖ 1) (homSigns s s' · = -1) =
          principalMinor M (homSigns s s' · = -1) *
            principalMinor ((y w : Matrix n' n' ℂ) ⊗ₖ 1) (homSigns s s' · = -1) :=
      principalMinor_mul fun _ j k _ hj hk ↦
        .inr (mem_blockDiagAlg.1 hy_mem j k fun h_sign ↦ hj (h_sign.trans hk))
    rw [realMultiplier, ← U.principalMinor_coe_inv, eq_div_of_mul_eq hy_ne (h_split _).symm]
    -- Group the rows and the columns by their sign.
    simp [← map_inv, ← mul_kronecker_mul, principalMinor_kronecker_one, one_kronecker,
      principalMinor_blockDiagonal, pairHom, pairSign,
      ← prod_fiberwise' s fun c ↦ principalMinor (y w) (s' · * c = -1),
      ← prod_fiberwise' s' fun c ↦ principalMinor (x w) (c * s · = -1)]
  -- The multiplier of `pairHomInf (x, y)` is the product of those at the places.
  have h_multiplier : realMultiplier (pairHomInf (x, y)) =
      ∏ w : NumberField.InfinitePlace E, realMultiplier (pairHom s' s (x w, y w)) :=
    realMultiplier_blockU _
  have h_twist (v : PairFock E s s') : realPairWeil γ γ' (x, y) v =
      (∏ w : NumberField.InfinitePlace E, (y w : Matrix n' n' ℂ).det ^ γ w *
        (x w : Matrix n n ℂ).det ^ (-γ' w)) • realWeil (pairHomInf (x, y)) v := rfl
  rw [h_twist, realWeil_polyVector_of_mem_blockDiagAlg h_mem,
    ← realMultiplier_of_mem_blockDiagAlg h_mem, h_multiplier, smul_smul, ← prod_mul_distrib]
  congrm (∏ w, ?_) • polyVector _ (aeval (fun c ↦ ?_) P)
  · -- The determinants of `x w` and `y w` are products of their two principal minors.
    rw [hΔ]
    simp [det_eq_prod_principalMinor, hx, hy, mul_zpow, zpow_sub₀, U.principalMinor_sign_ne_zero]
    ring
  · -- Only the variables at the place of `c` occur; there the entries are those of `y ⊗ₖ x⁻¹ᵀ`
    -- and of its inverse.
    rw [← map_inv]
    simp [pairHom, pairHomInf, pairSign, blockDiagonal_apply, sum_prod_type, mul_eq_one_iff_eq_inv]

end

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {γ γ' : NumberField.InfinitePlace E → ℤ} [WeilData E]
  (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- Let `a` have weight `γ` and `b` weight `γ'` (`HasWeight`, tame parts `ψ`, `ψ'`): at a real point
`z` of U(1), `a z = ∏_w z_w ^ γ w`, and likewise `b` with `γ'`. For a Fock vector `v` and `f` in
𝒮(`S.hom T`), write v ⊗ f = ∫ v(y) ϱ(y)f dy for the integrated Heisenberg action
(`New.Space.integrated`). Then for archimedean points x ∈ G_∞(s), y ∈ G_∞(s′), taken as adelic
elements with trivial finite part, ω_{a,b}(x,y)(v ⊗ f) = (Ω(x,y)v) ⊗ f, where ω_{a,b} is
`New.pairWeil S T a b` and Ω is `New.realPairWeil γ γ'`. -/
lemma pairWeil_integrated [HasWeight a γ ψ] [HasWeight b γ' ψ'] (x : GInf E s) (y : GInf E s')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((x, 1), y, 1) (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ γ' (x, y) v) f := by
  -- At a real point the characters act through their weights (`HasWeight.apply_eq`), and `ω`
  -- splits into the real action on `v` and the finite action on `f` (`omega_integrated`).
  simp [← Submonoid.one_def, pairWeil, G.onHom_eq, HasWeight.apply_eq, Prod.mk_one_one,
    omega_integrated, realPairWeil, prod_mul_distrib, pairHomInf, MonoidHom.pi]

/-- On `v ⊗ f`, for spaces `S`, `T` and characters `a`, `b` of weights `γ`, `γ'` (with tame parts
`ψ`, `ψ'`), the real part `(x, y)` of a pair acts on the Fock vector `v` by
`New.realPairWeil γ γ'`, and the finite part `(k, k')` acts on `f`. -/
lemma pairWeil_integrated_all {S : Space E n s} {T : Space E n' s'}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {a b : AutChar E} [HasWeight a γ ψ]
    [HasWeight b γ' ψ'] (x : GInf E s) (k : Gf E n) (y : GInf E s') (k' : Gf E n')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((x, k), y, k') (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ γ' (x, y) v) (pairWeil S T a b (k, k') f) := by
  -- Split the point into its real and its finite part.
  rw [← pairWeil_integrated_fin, ← pairWeil_integrated S T a b, rep_apply_apply]
  simp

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
-- module Solutions.GRHReadable.Lib.Weil.CompactLift.ThetaKernelDefs
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup

/-- The weight `(κ, e)` of rank `n` goes up to rank `n'` along the exponent `eb`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. There are three conditions: no column has
height strictly between `card n` and `card n'`, and `card n ≤ card n'` (`New.FitsRanks`); the
rank grows, `card n < card n'`; and `e τ = eb τ + κ τ (card n)`, since in rank `n` the columns of
height `card n` give a power of the determinant, whose exponent is added to `eb τ`. -/
def IsLiftWeight {Φ : Type} (n n' : Type) [Fintype n] [Fintype n'] (κ : Φ → ℕ → ℕ) (eb e : Φ → ℤ) :
    Prop :=
  -- `FitsRanks`: no column has a height strictly between the two ranks, and `card n ≤ card n'`.
  FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧
  Fintype.card n < Fintype.card n' ∧
  -- The columns of height `card n` are added to the exponent of the determinant.
  e = fun τ ↦ eb τ + κ τ (Fintype.card n)

section

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
  (V : Space E n s) (T : Space E n' s') (a b : AutChar E) (ea : InfinitePlace E → ℤ)
  (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

/-! ### The Fock polynomial and the finite Weil representation -/

/-- For a covector A and a vector ξ, the polynomial Aᵀ S_κ(z) ξ in the entries of the n′ × n
matrices z_τ, one for each infinite place τ, where S_κ = `schur κ`. S_κ(z) has rows indexed by
`WeylIndex n' κ` and columns by `WeylIndex n κ`, and its entries are polynomials in the z_τ. -/
def schurCoeffPoly {E : Type} [Field E] [NumberField E] {κ : InfinitePlace E → ℕ → ℕ}
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  C ∘ A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ X (τ, b, c)) *ᵥ C ∘ ξ

end

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.FiniteAction
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil representation of unitary pairs: finite action, sums, negation and change of point

This file studies the Weil representation `New.pairWeil` S T a b of a pair of unitary groups on
data on Hom(S,T). Here S and T are hermitian spaces of ranks n and n′, Hom(S,T) is the space of
n′ × n matrices, and θ denotes the theta functional. The file describes the action of finite points
on named data. It also describes the behaviour of the action and of θ when a space is split as a
sum, when the form of one space is negated, and when a point is moved.

## Main definitions and results

* `New.pairWeil_schrodingerOp_of_mem_supportedOn`: a pair supported on `A` and its conjugate
  (`New.Gf.supportedOn`) replaces `Ψ` by `Ψ (h⁻¹ · g)`, up to an explicit scalar.
* `New.pairWeil_schrodingerOp_of_mem`: an integral pair (`New.stdLevel`) moves `Ψ` and the vector
  together.
* `New.conj_weilMultiplier_of_eq_neg`, `New.exists_theta_negSource`: negation conjugates the
  multiplier and θ, up to a factor; `New.pairWeil_negSource`: it intertwines the actions of the pair
  once the characters are changed.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.weilMultiplier`: Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ), with d_τ the block of g_τ on the negative
  coordinates.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.
-/

noncomputable section

namespace New

/-!
## Action of finite points of a pair on named data

The action `New.pairWeil S T a b` of a pair `(g, h)`, finite or integral at `A`, on named data. Let
`A` be a set of finite places disjoint from its conjugate. A Schwartz–Bruhat function `Ψ` above `A`
(`New.IsSchwartzBruhat`) names the operator `(S.hom T).schrodingerOp A Ψ` on the space of data of
Hom(S, T).

* `New.pairWeil_eq_smul_of_projOn_eq`, `New.SiegelWeil.projOn_pairWeil`: the action on vectors that
  are vacua above `A` (fixed by `New.Space.projOn`).
-/

section PairFinite

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Kronecker _root_.Unitary _root_.Fintype _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.Space

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)}

/-! ### Supports, integrality and determinants -/

/-- For unitary `g`, the determinant on the conjugate of `A` is `x̄⁻¹`, with `x = detOn A g` the
idele equal to `det g` on `A` and to `1` elsewhere. -/
lemma Exchange.detOn_preimage_star (g : Gf E n) :
    detOn (star ⁻¹' A) g.val = star (detOn A g.val)⁻¹ := by
  ext <;> simp [detOn, cutGL, star_idem, ← det_conjTranspose, inv_eq_left_inv g.prop]

/-! ### Scalars and the finite multiplier -/

variable (n) in
/-- The scalar matrices, as a homomorphism from the finite adeles of norm one to `Gf E n`. -/
noncomputable def scalarFin : unitary (𝔸f E) →* Gf E n :=
  MonoidHom.codRestrict (MonoidHom.comp (GeneralLinearGroup.scalar n) Unitary.toUnits) (U 1)
    (by simp [star_mul_self_of_mem, U])

/-- Let `A` be disjoint from its conjugate. For `g` supported on `A` and its conjugate, the
determinant `detFin s g` of the adelic point `(1, g)` is `divStar x = x / x̄` with `x = detOn A g`,
the idele equal to `det g` on `A` and to `1` elsewhere. -/
lemma G.detFin_of_mem_supportedOn {A : Set (FinPlace E)} (hA : Set.IsConjDisjoint A) {g : Gf E n}
    (hg : g ∈ supportedOn n A) : detFin s g = divStar (detOn A g.val) := by
  -- `g` is `1` outside the disjoint sets `A` and `star ⁻¹' A`, so `det g` is a product of two parts
  have h_split :
      (det (s := s) (1, g)).val = (detOn A g.val).val * (detOn (star ⁻¹' A) g.val).val := by
    ext w
    · simp [↓det_fst]
    by_cases hw : w ∈ A
    · simp [↓det_atPlace, hw, show star w ∉ A from Set.disjoint_left.1 hA hw]
    by_cases hw_star : star w ∈ A
    · simp [↓det_atPlace, hw, hw_star]
    · simp [↓det_atPlace, hw, hw_star, mem_supportedOn.1 hg w hw hw_star]
  exact Subtype.ext (by rwa [Exchange.detOn_preimage_star] at h_split)

end

/-! ### The action on named data -/

end PairFinite

/-!
## Pairs under sums of spaces, negation of a form and change of point

* `New.negSource`: the change of coordinates `x ↦ (1, u⁻¹) x` from Hom(S⁻,T) to Hom(S,T), with
  u ∈ Ô of norm −1 and S⁻ = `S.neg` the space with the negated form; `negSource.map` pulls data
  on Hom(S,T) back to data on Hom(S⁻,T).
* `New.theta_boxProd_target`, `New.theta_boxProd_source`: θ of a product f ⊠ f' of data is
  θ(f)θ(f').
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.FrobeniusCongruence
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius congruence for `θ` and the coefficient of `z ^ (p - 1)` in `x`

Let `d ≡ 7` modulo `8` be a prime, `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`, and `p` a prime that does not split in `K`. This file proves that
`θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`. For `g = -log θ` it follows that
`q_p g(z) - g(π_p z)` lies in `π_p 𝒪[[y]]`. Independently of this congruence, it shows by a
recursion that at an inert prime the coefficient of `z ^ (p - 1)` in `x` is a unit; this is used in
the last step for the exponent on one curve (`New.CMLattice.norm_coeff_exponentSeries_eq_one`).

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`: it is `1`, `-1`, `0` when `p` is split, inert,
  ramified in `K`.
* `π_p = piPrime d p` is `√-d` for `p = d` and `p` otherwise; `q_p = primeNorm d p` is `p ^ 2` for
  inert `p` and `p` otherwise.
* `PadicPlace p` is the choice of a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`, and `taylorVia ιₚ f` is
  the Taylor series of `f` at `0`, with coefficients sent to `ℂ_[p]` by `ιₚ`.
* `θ`, `x`, `y` are the series of the theta function `C.θ`, of `C.translatedX z = ℘(z + t) - ℘(t)`
  and of `C.translatedY z = (℘'(z + t) - a₁ x(z)) / 2`. Here `t = C.t` is the chosen point of order
  two, the lattice is scaled so that `℘''(t) = 2`, and `a₁ = C.a₁` satisfies `a₁ ^ 2 = 12 ℘(t)`;
  moreover `g = C.negLogTheta = -log θ`.
* `C.integralSeriesRing = 𝒪[[y]]` is the ring of power series in `y` with coefficients in the
  valuation ring `𝒪` of `ℂ_[p]`.

## Main definitions and results

* `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`: at a non-split prime `p` the
  quotient `θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`.
* `New.CMLattice.exists_negLogTheta_frobenius_congruence`: `q_p g(z) - g(π_p z) ∈ π_p 𝒪[[y]]` for
  `g = -log θ`.
* `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`: at an inert prime `p` the coefficient
  of `z ^ (p - 1)` in the series `x` is a unit.
-/

/-!
## The Frobenius congruence for `θ`

The quotient `θ(π_p z) / θ(z) ^ q_p` is a polynomial in `x` of degree less than `q_p / 2`, so the
congruence can be checked below the degree `q_p`, where `π_p g` is integral.
-/

section FrobeniusCongruence

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]

/-- Let `d ≡ 7` modulo `8` be a prime. If the prime `p` does not split in `ℚ(√-d)`, that is
`chiK d p ≠ 1`, then `primeNorm d p`, which is `p ^ 2` or `p`, is odd, since the prime `2`
splits. -/
lemma odd_primeNorm (hp : chiK d p ≠ 1) : Odd (primeNorm d p) := by
  obtain ⟨e, -, h_eq⟩ : ∃ e : ℕ, e ≠ 0 ∧ primeNorm d p = p ^ e := exists_primeNorm_eq_pow d p
  rw [h_eq]
  exact ((Fact.out : p.Prime).odd_of_ne_two (ne_two_of_chiK_ne_one hp)).pow

/-- If `p` is inert in `ℚ(√-d)`, then `p < q_p = primeNorm d p = p ^ 2`. -/
lemma lt_primeNorm_of_chiK_eq_neg_one (hp : chiK d p = -1) : p < primeNorm d p := by
  rw [primeNorm, ite_eq_left hp]
  exact lt_self_pow₀ (Fact.out : p.Prime).one_lt one_lt_two

variable [PadicPlace p]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|q_p| = |π_p| ^ 2` in `ℂ_[p]`, as `q_p = ± π_p ^ 2`. -/
lemma norm_primeNorm (hp : chiK d p ≠ 1) : ‖(primeNorm d p : ℂ_[p])‖ = ‖ιₚ (piPrime d p)‖ ^ 2 := by
  obtain ⟨rfl, h_ram⟩ | ⟨hd, h_split | h_inert⟩ := chiK_cases d p
  · rw [piPrime, ite_eq_left rfl, ← norm_pow, map_I_mul_sqrt_sq, norm_neg, primeNorm, h_ram,
      ite_eq_right (by norm_num)]
  · exact absurd h_split hp
  · rw [piPrime, ite_eq_right hd, map_natCast, primeNorm, ite_eq_left h_inert, Nat.cast_pow,
      norm_pow]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|π_p| ≤ p ^ (-1 / (p - 1))` in `ℂ_[p]`, as `p ≥ 3` (the prime `2` splits) and the valuation of
`π_p` is at least `1 / 2`. -/
lemma norm_piPrime_le_rpow (hp : chiK d p ≠ 1) :
    ‖ιₚ (piPrime d p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ) := by
  have h_three : (3 : ℝ) ≤ p :=
    mod_cast (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
  have h_exponent : 1 / (p - 1 : ℝ) ≤ piPrimeValuation d p :=
    (one_div_le_one_div_of_le two_pos (by linarith)).trans (half_le_piPrimeValuation d p)
  rw [norm_piPrime]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg h_exponent)

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |√-d|` in `ℂ_[p]`, via the homomorphism
`ιₚ : ℂ →+* ℂ_[p]` that `PadicPlace p` chooses. -/
lemma norm_piPrime_le_norm_sqrt_neg : ‖ιₚ (piPrime d p)‖ ≤ ‖ιₚ (.I * √d)‖ := by
  obtain rfl | hd := eq_or_ne p d
  · rw [piPrime, ite_eq_left rfl]
  · have h_sq : ‖ιₚ (.I * √d)‖ ^ 2 = 1 := by
      rw [← norm_pow, map_I_mul_sqrt_sq, norm_neg,
        ((Nat.coprime_primes Fact.out Fact.out).2 hd).norm_natCast_eq_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |n|` in `ℂ_[p]` for `0 < n < q_p`. -/
lemma norm_piPrime_le_norm_natCast {n : ℕ} (hn_ne : n ≠ 0) (hn : n < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖(n : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  by_cases h_inert : chiK d p = -1
  · have hd : p ≠ d := by
      rintro rfl
      simp [chiK, ZMod.natCast_self] at h_inert
    have hn_lt : n < p ^ 2 := by rwa [primeNorm, ite_eq_left h_inert] at hn
    have h_pow_le : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn_ne.bot_lt pow_padicValNat_dvd
    have h_val : padicValNat p n ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1 (h_pow_le.trans_lt hn_lt))
    rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv,
      norm_natCast_eq_inv_pow_padicValNat hn_ne]
    calc (p : ℝ)⁻¹ = (p : ℝ)⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ)⁻¹ ^ padicValNat p n :=
        pow_le_pow_of_le_one (by positivity) p.cast_inv_le_one h_val
  · have hn_lt : n < p := by rwa [primeNorm, ite_eq_right h_inert] at hn
    rw [(Nat.coprime_of_lt_prime hn_ne hn_lt hp).norm_natCast_eq_one]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |(k + 2) (k + 1)|` in `ℂ_[p]` for
`k + 2 < q_p`, as one of the two factors is prime to `p`. -/
lemma norm_piPrime_le_norm_mul_succ {k : ℕ} (hk : k + 2 < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖((k + 2 : ℕ) : ℂ_[p]) * (k + 1 : ℕ)‖ := by
  have hp : p.Prime := Fact.out
  rw [norm_mul]
  by_cases h_dvd : p ∣ k + 1
  · have h_coprime : p.Coprime (k + 2) := hp.coprime_iff_not_dvd.2
      fun h_dvd_succ ↦ hp.not_dvd_one ((Nat.dvd_add_right h_dvd).1 h_dvd_succ)
    rw [h_coprime.norm_natCast_eq_one, one_mul]
    exact norm_piPrime_le_norm_natCast k.succ_ne_zero (by omega)
  · rw [(hp.coprime_iff_not_dvd.2 h_dvd).norm_natCast_eq_one, mul_one]
    exact norm_piPrime_le_norm_natCast (k + 1).succ_ne_zero hk

namespace CMLattice
variable (C : CMLattice d)

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`θ(π_p z) = θ(z) ^ q_p * R(x(z))` as power series over `ℂ_[p]`, for a polynomial `R` of degree less
than `q_p / 2`. -/
lemma exists_rescale_theta_eq_pow_mul_aeval (hp : chiK d p ≠ 1) :
    ∃ R : Polynomial ℂ_[p],
      2 * R.natDegree < primeNorm d p ∧
      rescale (ιₚ (piPrime d p)) (taylorVia ιₚ C.θ) =
        taylorVia ιₚ C.θ ^ primeNorm d p * R.aeval (taylorVia ιₚ C.translatedX) := by
  -- `θ(π z)` is an even section of degree `q` with integral torsion values.
  have h_isog : C.IsIsogeny C.periodPair (piPrime d p) (primeNorm d p) :=
    ⟨C.mul_mem_of_quadInt (piPrime_mem_quadInt d), by rw [piPrime_mul_conj d hp]⟩
  let f : ℂ → ℂ := fun z ↦ C.θ (piPrime d p * z)
  have h_mem : f ∈ C.sections (primeNorm d p) := by
    simpa only [one_mul] using C.comp_mul_mem_sections h_isog C.theta_mem
  have h_int : C.HasIntegralValues (primeNorm d p) f := by
    simpa only [one_mul] using C.hasIntegralValues_theta.comp_isogeny h_isog
  have h_even : f.Even := fun z ↦ by simp only [f, mul_neg, theta_neg]
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ, C.IsIntegralEvenExpansion (primeNorm d p) f R :=
    C.exists_polynomial_of_even h_mem h_int h_even
  refine ⟨R.map ιₚ, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : Odd (primeNorm d p) := odd_primeNorm hp
    have h_deg : 2 * R.natDegree ≤ primeNorm d p := hR.two_mul_natDegree_le
    grind [Polynomial.natDegree_map]
  · rw [← hR.taylorVia_eq, taylorVia, taylorVia, taylorAtZero_comp_mul, rescale_map]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|π_p| |g_n| ≤ 1` for the `n`-th coefficient `g_n` of `g` and `n < q_p`. -/
lemma norm_piPrime_mul_coeff_negLogTheta_le_one (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < primeNorm d p) : ‖ιₚ (piPrime d p)‖ * ‖coeff n C.negLogTheta‖ ≤ 1 := by
  match n with
  | 0 => simp [constantCoeff_negLogTheta]
  | 1 => simp [coeff_one_negLogTheta]
  | 2 =>
    have h_two : ‖(2 : ℂ_[p])‖ = 1 := mod_cast Nat.Coprime.norm_natCast_eq_one
      ((Nat.coprime_primes Fact.out Nat.prime_two).2 (ne_two_of_chiK_ne_one hp)) ℂ_[p]
    have h_sqrt : ‖ιₚ (.I * √d)‖ * ‖coeff 2 C.negLogTheta‖ ≤ 1 := by
      simpa only [norm_mul, h_two, one_mul] using C.norm_sqrt_mul_coeff_two_negLogTheta_le_one
    exact (mul_le_mul_of_nonneg_right norm_piPrime_le_norm_sqrt_neg (norm_nonneg _)).trans h_sqrt
  | k + 3 =>
    -- Compare the coefficients of `z ^ (k + 1)` in `g'' = g''(0) + x`.
    have h_coeff : ((k + 1 + 2 : ℕ) : ℂ_[p]) * (k + 1 + 1 : ℕ) * coeff (k + 3) C.negLogTheta =
        coeff (k + 1) (taylorVia ιₚ C.translatedX) := by
      have h_coeff_eq : coeff (k + 1) (d⁄dX _ (d⁄dX _ C.negLogTheta)) =
          coeff (k + 1) (taylorVia ιₚ C.translatedX) := by
        rw [C.derivative_derivative_negLogTheta, map_add, coeff_succ_C, zero_add]
      rw [← h_coeff_eq, coeff_derivative, coeff_derivative]
      push_cast
      ring
    calc ‖ιₚ (piPrime d p)‖ * ‖coeff (k + 3) C.negLogTheta‖
        ≤ ‖((k + 1 + 2 : ℕ) : ℂ_[p]) * (k + 1 + 1 : ℕ)‖ * ‖coeff (k + 3) C.negLogTheta‖ :=
          mul_le_mul_of_nonneg_right (norm_piPrime_le_norm_mul_succ hn) (norm_nonneg _)
      _ = ‖coeff (k + 1) (taylorVia ιₚ C.translatedX)‖ := by rw [← norm_mul, h_coeff]
      _ ≤ 1 := C.norm_coeff_le_one_of_lt C.taylorVia_translatedX_mem_integralSeriesRing (by omega)

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. For `n < q_p`
the `n`-th coefficient `(q_p - π_p ^ n) g_n` of `q_p g(z) - g(π_p z)` has norm at most `|π_p|`. -/
lemma norm_coeff_smul_negLogTheta_sub_rescale_le (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < primeNorm d p) :
    ‖coeff n ((primeNorm d p : ℂ_[p]) • C.negLogTheta -
      rescale (ιₚ (piPrime d p)) C.negLogTheta)‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  rw [map_sub, coeff_smul, coeff_rescale, smul_eq_mul, ← sub_mul, norm_mul]
  match n with
  | 0 => simp [constantCoeff_negLogTheta]
  | 1 => simp [coeff_one_negLogTheta]
  | k + 2 =>
    have h_bound : ‖ιₚ (piPrime d p)‖ * ‖coeff (k + 2) C.negLogTheta‖ ≤ 1 :=
      C.norm_piPrime_mul_coeff_negLogTheta_le_one hp hn
    set π : ℂ_[p] := ιₚ (piPrime d p)
    have h_factor : ‖(primeNorm d p : ℂ_[p]) - π ^ (k + 2)‖ ≤ ‖π‖ ^ 2 := by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le (norm_primeNorm hp).le ?_)
      rw [norm_neg, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg π) (norm_piPrime_lt_one d).le (Nat.le_add_left 2 k)
    calc ‖(primeNorm d p : ℂ_[p]) - π ^ (k + 2)‖ * ‖coeff (k + 2) C.negLogTheta‖
        ≤ ‖π‖ ^ 2 * ‖coeff (k + 2) C.negLogTheta‖ := by gcongr
      _ = ‖π‖ * (‖π‖ * ‖coeff (k + 2) C.negLogTheta‖) := by ring
      _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg π) h_bound

/-- The Frobenius congruence. Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split
in `ℚ(√-d)`. The Taylor series of `θ` at `0`, mapped by the chosen `ιₚ : ℂ →+* ℂ_[p]`, satisfies
`θ(π_p z) = θ(z) ^ q_p * (1 + π_p H)` for some `H ∈ 𝒪[[y]]`. -/
lemma exists_rescale_theta_eq_pow_mul_one_add_smul (hp : chiK d p ≠ 1) :
    ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      rescale (ιₚ (piPrime d p)) (taylorVia ιₚ C.θ) =
        taylorVia ιₚ C.θ ^ primeNorm d p * (1 + ιₚ (piPrime d p) • H) := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  obtain ⟨R, h_deg, hR⟩ : ∃ R : Polynomial ℂ_[p], 2 * R.natDegree < primeNorm d p ∧
      rescale π (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ primeNorm d p * R.aeval x :=
    C.exists_rescale_theta_eq_pow_mul_aeval hp
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  -- `R(x) = exp (q g(z) - g(π z))` is `1` modulo `π` below the degree `q`.
  have h_low (n : ℕ) (hn : n < primeNorm d p) : ‖coeff n ((R - 1).aeval x)‖ ≤ ‖π‖ := by
    rw [map_sub, map_one, ← C.expSubst_smul_negLogTheta_sub_rescale_eq hR]
    exact norm_coeff_expSubst_sub_one_le (norm_piPrime_le_rpow hp)
      (constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta _ _)
      (fun k hk ↦ C.norm_coeff_smul_negLogTheta_sub_rescale_le hp hk) hn
  -- Hence `π` divides the coefficients of `R - 1`, as `x = z ^ 2 + ⋯` is integral in these degrees.
  have h_dvd (i : ℕ) (hi : 2 * i < primeNorm d p) : ‖(R - 1).coeff i‖ ≤ ‖π‖ :=
    norm_coeff_le_of_aeval C.X_sq_dvd_taylorVia_translatedX C.coeff_two_taylorVia_translatedX
      (fun k hk ↦ C.norm_coeff_le_one_of_lt hx hk) h_low hi
  have h_deg_le : (R - 1).natDegree ≤ R.natDegree := by simpa using R.natDegree_sub_le 1
  refine ⟨π⁻¹ • (R - 1).aeval x, ?_, ?_⟩
  · rw [Polynomial.aeval_eq_sum_range, Finset.smul_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [smul_smul]
    refine C.isSeriesGenerator_translatedY.smul_mem ?_ (pow_mem hx i)
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (h_dvd i (by grind)) (norm_nonneg π)
  · rw [smul_inv_smul₀ ((map_ne_zero ιₚ).2 (piPrime_ne_zero d)), map_sub, map_one, add_sub_cancel,
      hR]

/-- The logarithm of the Frobenius congruence. Let `d ≡ 7` modulo `8` be a prime and `p` a prime
that does not split in `ℚ(√-d)`. Then `q_p g(z) - g(π_p z) = π_p H` for some `H ∈ 𝒪[[y]]`. -/
lemma exists_negLogTheta_frobenius_congruence (hp : chiK d p ≠ 1) :
    ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale (ιₚ (piPrime d p)) C.negLogTheta =
        ιₚ (piPrime d p) • H := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  obtain ⟨H, hH, h_eq⟩ : ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      rescale π (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ primeNorm d p * (1 + π • H) :=
    C.exists_rescale_theta_eq_pow_mul_one_add_smul hp
  have hπ : π ≠ 0 := (map_ne_zero ιₚ).2 (piPrime_ne_zero d)
  let G : ℂ_[p]⟦X⟧ := π⁻¹ • ((primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale π C.negLogTheta)
  have hG : π • G = (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale π C.negLogTheta :=
    smul_inv_smul₀ hπ _
  have hG_zero : constantCoeff G = 0 := by
    rw [constantCoeff_smul, constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta, smul_zero]
  have h_exp : expSubst (π • G) = 1 + π • H := by
    rw [hG, C.expSubst_smul_negLogTheta_sub_rescale_eq h_eq]
  exact ⟨G, C.isSeriesGenerator_translatedY.mem_of_expSubst_smul_eq hπ (norm_piPrime_le_rpow hp)
    hG_zero hH h_exp, hG.symm⟩

end CMLattice

end New

end FrobeniusCongruence

/-!
## The coefficient of `z ^ (p - 1)` in `x` at an inert prime

The numbers `h_n = [z ^ (p - 1)] x ^ n` satisfy a three-term recursion modulo `p` that leads from
`h_0 = 0` and `h_1` to `h_((p - 1) / 2) = 1`.
-/

section SupersingularCoeff

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New.CMLattice

section Derivatives
variable {d : ℕ} (C : CMLattice d)
variable {K : Type*} [Field K] [CharZero K] (ι : ℂ →+* K)

/-- `x'² = 4 x³ + a₁² x² + 4 x` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients
mapped to `K` by `ι`. -/
lemma derivative_taylorVia_translatedX_sq :
    d⁄dX _ (taylorVia ι C.translatedX) ^ 2 = 4 * taylorVia ι C.translatedX ^ 3 +
      .C (ι C.a₁) ^ 2 * taylorVia ι C.translatedX ^ 2 + 4 * taylorVia ι C.translatedX := by
  rw [derivative_taylorVia_translatedX]
  linear_combination 4 * C.taylorVia_curve_eq ι

/-- `x'' = 6 x² + a₁² x + 2` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients
mapped to `K` by `ι`. -/
lemma derivative_derivative_taylorVia_translatedX :
    d⁄dX _ (d⁄dX _ (taylorVia ι C.translatedX)) = 6 * taylorVia ι C.translatedX ^ 2 +
      .C (ι C.a₁) ^ 2 * taylorVia ι C.translatedX + 2 := by
  have h_deriv : d⁄dX _ (d⁄dX _ (taylorVia ι C.translatedX)) =
      2 * d⁄dX _ (taylorVia ι C.translatedY) +
        .C (ι C.a₁) * d⁄dX _ (taylorVia ι C.translatedX) := by
    conv_lhs => rw [derivative_taylorVia_translatedX]
    simp [two_mul, Derivation.leibniz]
  rw [h_deriv, derivative_taylorVia_translatedY, derivative_taylorVia_translatedX]
  ring

/-- `(xⁿ x')' = (4 n + 6) xⁿ⁺² + (n + 1) a₁² xⁿ⁺¹ + (4 n + 2) xⁿ` for the Taylor series `x` of
`℘(z + t) - ℘(t)`, with coefficients mapped to `K` by `ι`. -/
lemma derivative_pow_mul_derivative_taylorVia_translatedX (n : ℕ) :
    d⁄dX _ (taylorVia ι C.translatedX ^ n * d⁄dX _ (taylorVia ι C.translatedX)) =
      (4 * n + 6 : K) • taylorVia ι C.translatedX ^ (n + 2) +
      ((n + 1) * ι C.a₁ ^ 2 : K) • taylorVia ι C.translatedX ^ (n + 1) +
      (4 * n + 2 : K) • taylorVia ι C.translatedX ^ n := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_derivative_taylorVia_translatedX]
  simp only [smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_ofNat,
    map_natCast, map_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination
      (n + 1) * taylorVia ι C.translatedX ^ n * C.derivative_taylorVia_translatedX_sq ι

end Derivatives

variable {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. The numbers
`h_n = [z ^ (p - 1)] x ^ n` satisfy a recursion modulo the maximal ideal: `(4 n + 6)
h_(n + 2) + (n + 1) a₁² h_(n + 1) + (4 n + 2) h_n` has norm less than `1`. -/
lemma norm_coeff_pow_taylorVia_translatedX_recursion_lt_one (hp : chiK d p = -1) (n : ℕ) :
    ‖(4 * n + 6) * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 2)) +
      (n + 1) * ιₚ C.a₁ ^ 2 * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 1)) +
      (4 * n + 2) * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)‖ < 1 := by
  -- This is the coefficient of `z ^ (p - 1)` in `(xⁿ x')'`, so `p` times an integral number.
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX with hx
  have hx_mem : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have h_int : ‖coeff p (x ^ n * d⁄dX _ x)‖ ≤ 1 := C.norm_coeff_le_one_of_lt
    (mul_mem (pow_mem hx_mem n) (C.derivative_mem_integralSeriesRing hx_mem))
    (lt_primeNorm_of_chiK_eq_neg_one hp)
  have h_deriv : coeff (p - 1) (d⁄dX _ (x ^ n * d⁄dX _ x)) =
      coeff p (x ^ n * d⁄dX _ x) * (p : ℂ_[p]) := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  calc _ = ‖coeff (p - 1) (d⁄dX _ (x ^ n * d⁄dX _ x))‖ := by
        simp only [hx, C.derivative_pow_mul_derivative_taylorVia_translatedX ιₚ n, map_add,
          coeff_smul, smul_eq_mul]
    _ = ‖coeff p (x ^ n * d⁄dX _ x)‖ * ‖(p : ℂ_[p])‖ := by rw [h_deriv, norm_mul]
    _ < 1 := (mul_le_of_le_one_left (norm_nonneg _) h_int).trans_lt norm_p_lt_one

omit [PrimeSevenModEight d] in
/-- The coefficient of `z ^ (2 m)` in `x ^ m` is `1`, as the Taylor series `x` of
`℘(z + t) - ℘(t)`, mapped by `ιₚ : ℂ →+* ℂ_[p]`, is `z² + ⋯`. Here `t = C.t` is the chosen point of
order two, with `℘''(t) = 2`. -/
lemma coeff_two_mul_taylorVia_translatedX_pow (m : ℕ) :
    coeff (2 * m) (taylorVia ιₚ C.translatedX ^ m) = (1 : ℂ_[p]) := by
  obtain ⟨u, hu⟩ : X ^ 2 ∣ taylorVia ιₚ C.translatedX := C.X_sq_dvd_taylorVia_translatedX
  have hu_one : constantCoeff u = 1 := by
    simpa [hu, coeff_X_pow_mul'] using C.coeff_two_taylorVia_translatedX (p := p)
  simp [hu, mul_pow, ← pow_mul, coeff_X_pow_mul', hu_one]

/-- Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. If the
coefficient of `z ^ (p - 1)` in `x` has norm less than `1`, then so does that in `x ^ n` for every
`n ≤ m`, by the recursion for these coefficients. -/
lemma norm_coeff_pow_taylorVia_translatedX_lt_one (hp : chiK d p = -1) {m : ℕ}
    (hp_eq : p = 2 * m + 1) (h_lt : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ < 1)
    {n : ℕ} (hn : n ≤ m) :
    ‖coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)‖ < 1 := by
  have hp_prime : p.Prime := Fact.out
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff_one, Nat.sub_ne_zero_of_lt hp_prime.one_lt]
  | one => simpa only [pow_one] using h_lt
  | more n ih₀ ih₁ =>
    set c₀ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)
    set c₁ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 1))
    set c₂ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 2))
    have h_rec : ‖(4 * n + 6) * c₂ + (n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀‖ < 1 :=
      C.norm_coeff_pow_taylorVia_translatedX_recursion_lt_one hp n
    -- `4 n + 6 = 2 (2 n + 3)` with `p` odd and `2 n + 3 < p`.
    have h_coprime : p.Coprime (2 * (2 * n + 3)) :=
      .mul_right (Nat.coprime_two_right.2 ⟨m, hp_eq⟩)
        (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) (by omega) hp_prime)
    have h_unit : ‖(4 * n + 6 : ℂ_[p])‖ = 1 := by
      rw [← h_coprime.norm_natCast_eq_one ℂ_[p]]
      norm_num [mul_add, ← mul_assoc]
    have h_factor₁ : ‖(n + 1) * ιₚ C.a₁ ^ 2‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans
        (pow_le_one₀ (norm_nonneg _) C.norm_a₁_le_one)
      exact_mod_cast norm_natCast_le_one ℂ_[p] (n + 1)
    have h_lower : ‖(n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀‖ < 1 :=
      norm_lt_one_of_eq_mul_add_mul h_factor₁ (mod_cast norm_natCast_le_one ℂ_[p] (4 * n + 2))
        rfl (ih₁ (by omega)) (ih₀ (by omega))
    calc ‖c₂‖ = ‖(4 * n + 6) * c₂‖ := by rw [norm_mul, h_unit, one_mul]
      _ = ‖((4 * n + 6) * c₂ + (n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀) +
            -((n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀)‖ := by ring_nf
      _ < 1 := (norm_add_le_max _ _).trans_lt (max_lt h_rec (by rwa [norm_neg]))

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. The coefficient of
`z ^ (p - 1)` in the Taylor series `x` of `℘(z + t) - ℘(t)`, mapped by `ιₚ : ℂ →+* ℂ_[p]`, has norm
`1`. -/
lemma norm_coeff_taylorVia_translatedX_eq_one (hp : chiK d p = -1) :
    ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ = 1 := by
  -- If this coefficient is not a unit, neither is that in `x ^ m` for `p = 2 m + 1`, which is `1`.
  obtain ⟨m, hp_eq⟩ : Odd p :=
    (Fact.out : p.Prime).odd_of_ne_two (ne_two_of_chiK_ne_one (by simp [hp] : chiK d p ≠ 1))
  have h_le : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ ≤ 1 :=
    C.norm_coeff_le_one_of_lt C.taylorVia_translatedX_mem_integralSeriesRing
      ((Nat.sub_le p 1).trans_lt (lt_primeNorm_of_chiK_eq_neg_one hp))
  refine h_le.eq_of_not_lt fun h_lt ↦ ?_
  have h_last : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX ^ m)‖ < 1 :=
    C.norm_coeff_pow_taylorVia_translatedX_lt_one hp hp_eq h_lt le_rfl
  simp [show p - 1 = 2 * m by omega, C.coeff_two_mul_taylorVia_translatedX_pow m] at h_last

end New.CMLattice

end SupersingularCoeff
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.Exponent
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The exponent on one curve

Let `d ≡ 7` mod `8` be a prime (`PrimeSevenModEight d`), let `p` be a prime that does not split in
`ℚ(√-d)`, and let `𝒪` (`valRingCp p`) be the ring of integers of `ℂ_p`; a series is integral if its
coefficients lie in `𝒪`.

* `New.CMLattice.exists_exponent_tsum`: for some `ϖ` of valuation `ρ_p` the series `θ(ϖ z)` is
  integral up to one exponential `exp (c_ϖ Ξ₁)`, where `c_ϖ = ϖ ^ (p + 1) / p`, the series `Ξ₁` is
  integral, and modulo `π_p` it has only terms `(z ^ p ^ e * z) ^ p ^ j` with `e ∈ I_p°`
  (`partnerExponents d p`: the odd numbers, and all numbers if `p = d`).

The proof has four steps.

1. Averaging `ζ ^ (-p - 1) g(ζ z)` over the `(q_p - 1)`-th roots of unity `ζ` replaces `g = -log θ`
   by its part `g^♭` in the degrees `≡ p + 1` mod `q_p - 1`.
2. The Frobenius congruence gives a functional equation for `Ξ₁ = -g^♭(ϖ z) / c_ϖ`.
3. The equation is solved degree by degree. With `Y = T(ϖ z) / ϖ ≡ ∑_j z ^ q_p ^ j` and a number
   `λ ∈ 𝒪` one has `Ξ₁ ≡ λ Y ^ (p + 1)` for inert `p` and `Ξ₁ ≡ λ (Y ^ 2 - z ^ 2 / 2)` for `p = d`.
   The coefficients of the terms are `λ` in the first case, and `λ / 2`, `λ` or `2 λ` in the second.
4. For inert `p` the coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit, and so is `λ`.

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`; the prime `p` is non-split if `chiK d p ≠ 1`.
* `q_p = primeNorm d p` is the norm of a prime above `p`, `π_p = piPrime d p` is `√-d` if `p = d`
  and `p` otherwise, and `ρ_p = varpiValuation d p` is `v(π_p) / (q_p - 1)` with `v(p) = 1`.
* `C : CMLattice d` is a lattice in `ℂ` that is stable under the ring of integers of `ℚ(√-d)`, with
  a chosen point `t` of order two.
* `taylorVia ιₚ C.θ` is the Taylor series over `ℂ_p` of the theta function `θ` of `C`, along the
  embedding `ιₚ : ℂ →+* ℂ_[p]` fixed by `PadicPlace p`, and `C.negLogTheta` is `g = -log θ`.
* `C.integralSeriesRing` is the ring `𝒪[[y]] = 𝒪[[T]]`, where `y` is the Taylor series of
  `C.translatedY` and `T = C.formalParam` is the formal parameter.

## Relation to the literature

Earlier bounds for one curve at inert primes, which are not used: Bannai–Kobayashi, Algebraic theta
functions and the p-adic interpolation of Eisenstein–Kronecker numbers (first arXiv version, Theorem
4.1); Bannai–Kobayashi, Integral structures on p-adic Fourier theory; Bannai–Kobayashi–Yasuda, The
radius of convergence of the p-adic sigma function; Fujiwara, On divisibilities of special values of
real analytic Eisenstein series.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New

lemma leastFlatDegree_pos (d p : ℕ) : 0 < leastFlatDegree d p := by
  grind [leastFlatDegree]

/-- Let `G` be a series over the ring of integers `𝒪 = valRingCp p` of `ℂ_p`, read over `ℂ_p` by
`seriesToCp`, and let `i < m`. The part `congruencePart m i` of `G` in the degrees `≡ i` mod `m` is
`l X ^ i + X ^ (i + m) H` with `l ∈ 𝒪` and `H ∈ 𝒪[[X]]`. -/
lemma exists_congruencePart_eq_smul_X_pow_add {p : ℕ} [Fact p.Prime] {m i : ℕ} (hi : i < m)
    (G : (valRingCp p)⟦X⟧) :
    ∃ (l : valRingCp p) (H : (valRingCp p)⟦X⟧),
      congruencePart m i (seriesToCp G) = (l : ℂ_[p]) • X ^ i + X ^ (i + m) * seriesToCp H := by
  refine ⟨coeff i G, mk fun k ↦ if i + m + k ≡ i [MOD m] then coeff (i + m + k) G else 0, ?_⟩
  ext n
  simp only [congruencePart, coeff_mk, map_add, coeff_smul, coeff_X_pow, coeff_X_pow_mul',
    coeff_seriesToCp, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h_large : i + m ≤ n
  · -- From the degree `i + m` on the part agrees with the shifted series.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h_large
    rw [ite_eq_right (by omega : i + m + k ≠ i), ite_eq_left h_large, Nat.add_sub_cancel_left,
      zero_add]
    split_ifs <;> rfl
  · -- Below the degree `i + m` only the degree `i` is congruent to `i`.
    have h_iff : n ≡ i [MOD m] ↔ n = i :=
      ⟨fun h ↦ h.eq_of_abs_lt (abs_lt.2 (by omega)), fun h ↦ by rw [h]⟩
    simp only [h_iff, ite_eq_right h_large, add_zero]
    split_ifs with h_eq <;> simp [h_eq]

/-- A number of norm `p ^ r` is not zero. -/
lemma ne_zero_of_norm_eq_rpow {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} {r : ℝ}
    (hx : ‖x‖ = (p : ℝ) ^ r) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _

/-- Let `𝒪 = valRingCp p` be the ring of integers of `ℂ_p`. A series `F` over `ℂ_p` whose
coefficients are congruent modulo `π ∈ 𝒪` to those of an integral series `G` comes from an integral
series `Ξ` by `seriesToCp`, and `Ξ ≡ G` modulo `π`. -/
lemma exists_seriesToCp_eq_and_C_dvd_sub {p : ℕ} [Fact p.Prime] {π : valRingCp p} {F : ℂ_[p]⟦X⟧}
    {G : (valRingCp p)⟦X⟧} (h : ∀ n : ℕ, ‖coeff n F - (coeff n G).val‖ ≤ ‖π.val‖) :
    ∃ Ξ : (valRingCp p)⟦X⟧, seriesToCp Ξ = F ∧ C π ∣ Ξ - G := by
  obtain ⟨D, hD⟩ : ∃ D : (valRingCp p)⟦X⟧, seriesToCp D = F - seriesToCp G :=
    mem_range_seriesToCp.2 fun n ↦ (h n).trans π.property
  refine ⟨D + G, by rw [map_add, hD, sub_add_cancel], ?_⟩
  rw [add_sub_cancel_right]
  refine C_dvd_iff_dvd_coeff.2 fun n ↦ dvd_iff_norm_le.2 ?_
  rw [← coeff_seriesToCp, hD]
  exact h n

section Numbers
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]

/-- For a prime `d ≡ 7` mod `8` the Legendre symbol `chiK d p = (p / d)` vanishes at `p = d`. -/
lemma chiK_eq_zero_of_ramified (hd : p = d) : chiK d p = 0 :=
  (chiK_cases d p).elim (·.2) fun h ↦ absurd hd h.1

variable [PadicPlace p]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime with Legendre symbol `chiK d p = (p / d) ≠ 1`.
The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p` are `√-d`, `p`,
`2` if `p = d`, and `p`, `p²`, `p + 1` if `p` is inert; `π_p` is read in `ℂ_p` by the embedding `ιₚ`
that `PadicPlace p` fixes. If `ϖ ≠ 0` and `‖ϖ‖ ^ (q_p - 1) = ‖π_p‖`, then `π_p ϖ ^ i₀ / (q_p c_ϖ)`
has norm one. -/
lemma norm_piPrime_mul_pow_leastFlatDegree_div (hp : chiK d p ≠ 1) {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ^ (primeNorm d p - 1) = ‖ιₚ (piPrime d p)‖) :
    ‖ιₚ (piPrime d p) * ϖ ^ leastFlatDegree d p / (primeNorm d p * (ϖ ^ (p + 1) / p))‖ = 1 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
  · have h_norm : ‖ιₚ (piPrime d p)‖ = ‖ϖ ^ (p - 1)‖ := by rw [norm_pow, ← hϖ, hq]
    have h_eq : ιₚ (piPrime d p) * ϖ ^ 2 / (p * (ϖ ^ (p + 1) / p)) =
        ιₚ (piPrime d p) / ϖ ^ (p - 1) := by
      rw [pow_succ ϖ p, ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero ϖ]
      field
    rw [leastFlatDegree, ite_eq_left hd, hq, h_eq, norm_div, h_norm,
      div_self (norm_ne_zero_iff.2 (pow_ne_zero _ hϖ0))]
  · have h_eq : (p : ℂ_[p]) * ϖ ^ (p + 1) / (p ^ 2 * (ϖ ^ (p + 1) / p)) = 1 := by field
    rw [leastFlatDegree, piPrime, ite_eq_right hpd_ne, ite_eq_right hpd_ne, hq, map_natCast,
      Nat.cast_pow, h_eq, norm_one]

omit [PrimeSevenModEight d] in
lemma piPrime_sq_of_ramified (hd : p = d) : ιₚ (piPrime d p) ^ 2 = -(p : ℂ_[p]) := by
  rw [piPrime, ite_eq_left hd, map_I_mul_sqrt_sq, ← hd]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime that is non-split in `ℚ(√-d)`. Let
`π_p = piPrime d p` be `√-d` if `p = d` and `p` otherwise, mapped to `ℂ_p` by the place `ιₚ`, and
let `q_p = primeNorm d p` be the norm of a prime above `p`. For `n > 2` we have
`‖π_p ^ n / q_p‖ ≤ ‖π_p‖`: the number `π_p ^ n / q_p` is `p ^ (n - 2)` if `p` is inert, and
`-π_p ^ (n - 2)` if `p = d`. -/
lemma norm_piPrime_pow_div_le (hp : chiK d p ≠ 1) {n : ℕ} (hn : 2 < n) :
    ‖ιₚ (piPrime d p) ^ n / primeNorm d p‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 + (k + 1) := ⟨n - 3, by omega⟩
  have h_eq : ‖ιₚ (piPrime d p) ^ (2 + (k + 1)) / primeNorm d p‖ =
      ‖ιₚ (piPrime d p)‖ ^ (k + 1) := by
    rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
    · -- Here `π_p ^ 2 = -p`.
      simp [hq, pow_add, piPrime_sq_of_ramified hd, hp0]
    · simp [hq, piPrime, hpd_ne, pow_add, hp0]
  rw [h_eq]
  exact pow_le_of_le_one (norm_nonneg _) (norm_piPrime_lt_one d).le k.succ_ne_zero

end Numbers

namespace CMLattice
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

/-! ## Step 1: averaging -/

lemma constantCoeff_negLogThetaPart : constantCoeff C.negLogThetaPart = (0 : ℂ_[p]) := by
  rw [← coeff_zero_eq_constantCoeff_apply, negLogThetaPart, congruencePart, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_negLogTheta, ite_self]

/-- Let `g = -log θ` and let `g^♭` be its part in the degrees `≡ p + 1` mod `q_p - 1`. The series
`θ exp g^♭ = exp (g^♭ - g)`, with `exp a` written `expSubst a`, lies in the ring `𝒪[[y]]` of series
with coefficients of norm at most one in the Taylor series of `y = C.translatedY`. -/
lemma expSubst_negLogThetaPart_sub_mem :
    expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ∈ C.integralSeriesRing := by
  -- Its `(q_p - 1)`-th power is the product of the `exp (ζ ^ (-p - 1) g(ζ z) - g(z))` over the
  -- `(q_p - 1)`-th roots of unity `ζ`, and `q_p - 1` is prime to `p`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (primeNorm d p - 1)
  let term (i : ℕ) : ℂ_[p]⟦X⟧ :=
    (ζ ^ i)⁻¹ ^ (p + 1) • rescale (ζ ^ i) C.negLogTheta - C.negLogTheta
  have h_zero : constantCoeff (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta]
  have h_term_zero (i : ℕ) : constantCoeff (term i) = 0 := by
    simp [term, constantCoeff_negLogTheta]
  have h_sum : ∑ _i ∈ range (primeNorm d p - 1), (C.negLogThetaPart - C.negLogTheta) =
      ∑ i ∈ range (primeNorm d p - 1), term i := by
    rw [sum_sub_distrib, sum_sub_distrib, negLogThetaPart, congruencePart_eq_sum hζ, sum_const,
      card_range, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_inv_smul₀ (NeZero.ne _)]
  have h_prod : expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ^ (primeNorm d p - 1) =
      ∏ i ∈ range (primeNorm d p - 1), expSubst (term i) := by
    rw [← expSubst_sum h_term_zero, ← h_sum, expSubst_sum fun _ ↦ h_zero, prod_const, card_range]
  refine C.isSeriesGenerator_translatedY.expSubst_mem_of_pow_mem
    (coprime_primeNorm_sub_one d p) h_zero ?_
  rw [h_prod]
  exact prod_mem fun i _ ↦ C.expSubst_rescale_sub_mem_of_pow_eq_one
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])

/-- For `ϖ ≠ 0` the exponent `Ξ₁ = C.exponentSeries ϖ` satisfies `c_ϖ Ξ₁ = -g^♭(ϖ z)`, where
`c_ϖ = ϖ ^ (p + 1) / p` and `g^♭ = C.negLogThetaPart`. -/
lemma smul_exponentSeries {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0) :
    (ϖ ^ (p + 1) / p) • C.exponentSeries ϖ = -rescale ϖ C.negLogThetaPart := by
  simp [exponentSeries, smul_smul, hϖ0, (Fact.out : p.Prime).ne_zero]

/-- Let `θ` be the Taylor series of `C.θ`, the twisted translate of the sigma function of `C` by the
point `C.t` of order two, normalised to `θ(0) = 1` and read in `ℂ_p` by the embedding `ιₚ`. Let
`ϖ ≠ 0` have valuation at least `ρ_p = v(π_p) / (q_p - 1)`. Then `θ(ϖ z) = W exp (c_ϖ Ξ₁)` for a
series `W` over the integers of `ℂ_p`. -/
lemma exists_rescale_theta_eq_mul_expSubst {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ W : (valRingCp p)⟦X⟧, rescale ϖ (taylorVia ιₚ C.θ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • C.exponentSeries ϖ) := by
  obtain ⟨W, hW⟩ := C.rescale_mem_range_seriesToCp hϖ C.expSubst_negLogThetaPart_sub_mem
  have h_flat_zero : constantCoeff (-C.negLogThetaPart : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart]
  have h_theta : taylorVia ιₚ C.θ = expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) *
      expSubst (-C.negLogThetaPart : ℂ_[p]⟦X⟧) := by
    rw [← expSubst_add _ (by simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta])
      h_flat_zero, taylorVia_theta_eq_expSubst, ← sub_eq_add_neg, sub_sub_cancel_left]
  refine ⟨W, ?_⟩
  rw [h_theta, map_mul, hW, smul_exponentSeries C hϖ0, rescale_subst h_flat_zero, map_neg]

/-! ## Step 2: the functional equation -/

/-- Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of
the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. Let `i < q_p - 1`.
For `H ∈ 𝒪[[T]]` the part of `H` in the degrees `≡ i` mod `q_p - 1` has the form
`l T ^ i + T ^ (i + q_p - 1) H'` with `l ∈ 𝒪` and `H' ∈ 𝒪[[T]]`. -/
lemma exists_congruencePart_eq_smul_formalParam_pow_add {i : ℕ} (hi : i < primeNorm d p - 1)
    {H : ℂ_[p]⟦X⟧} (hH : H ∈ C.integralSeriesRing) :
    ∃ l : valRingCp p, ∃ H' ∈ C.integralSeriesRing,
      congruencePart (primeNorm d p - 1) i H =
        (l : ℂ_[p]) • C.formalParam ^ i + C.formalParam ^ (i + (primeNorm d p - 1)) * H' := by
  have h_subst : HasSubst (C.formalParam : ℂ_[p]⟦X⟧) :=
    .of_constantCoeff_zero' C.constantCoeff_formalParam
  obtain ⟨G, rfl⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hH
  -- Split the series `G` in `X` and then substitute `X = T`.
  obtain ⟨l, G', hG⟩ := exists_congruencePart_eq_smul_X_pow_add hi G
  refine ⟨l, subst C.formalParam (seriesToCp G'),
    C.mem_integralSeriesRing_iff_exists_subst_formalParam.2 ⟨G', rfl⟩, ?_⟩
  rw [congruencePart_subst_formalParam, hG, subst_add h_subst, subst_smul h_subst,
    subst_mul h_subst, subst_pow h_subst, subst_pow h_subst, subst_X h_subst]

/-- The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees
`≡ p + 1` mod `q_p - 1`. Let `d ≡ 7` mod `8` be a prime and `p` a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p` are
`√-d`, `p`, `2` if `p = d`, and `p`, `p²`, `p + 1` if `p` is inert. The formal parameter
`T = C.formalParam` is the part in the degrees `≡ 1` mod `q_p - 1` of the Taylor series of the
coordinate function `y = C.translatedY`. Then `q_p g^♭(z) - g^♭(ιₚ π_p z) = ιₚ π_p (l T ^ i₀ + T ^
(i₀ + q_p - 1) H)` for some `l ∈ 𝒪` and `H ∈ 𝒪[[T]]`. -/
lemma exists_smul_negLogThetaPart_sub_rescale_eq (hp : chiK d p ≠ 1) :
    ∃ l : valRingCp p, ∃ H ∈ C.integralSeriesRing,
      (primeNorm d p : ℂ_[p]) • C.negLogThetaPart - rescale (ιₚ (piPrime d p)) C.negLogThetaPart =
        ιₚ (piPrime d p) • ((l : ℂ_[p]) • C.formalParam ^ leastFlatDegree d p +
          C.formalParam ^ (leastFlatDegree d p + (primeNorm d p - 1)) * H) := by
  obtain ⟨G, hG, h_frob⟩ : ∃ G ∈ C.integralSeriesRing,
      (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale (ιₚ (piPrime d p)) C.negLogTheta =
        ιₚ (piPrime d p) • G :=
    C.exists_negLogTheta_frobenius_congruence hp
  obtain ⟨l, H, hH, h_part⟩ :=
    C.exists_congruencePart_eq_smul_formalParam_pow_add (leastFlatDegree_lt hp) hG
  refine ⟨l, H, hH, ?_⟩
  have h_mod (n : ℕ) :
      n ≡ p + 1 [MOD primeNorm d p - 1] ↔ n ≡ leastFlatDegree d p [MOD primeNorm d p - 1] :=
    ⟨(·.trans (add_one_modEq_leastFlatDegree hp)),
      (·.trans (add_one_modEq_leastFlatDegree hp).symm)⟩
  rw [← h_part]
  ext n
  have h_coeff : primeNorm d p * coeff n C.negLogTheta -
      ιₚ (piPrime d p) ^ n * coeff n C.negLogTheta = ιₚ (piPrime d p) * coeff n G := by
    simpa only [map_sub, coeff_smul, coeff_rescale, smul_eq_mul] using congrArg (coeff n) h_frob
  simp only [negLogThetaPart, congruencePart, map_sub, coeff_smul, coeff_rescale, coeff_mk,
    smul_eq_mul, mul_ite, mul_zero, h_mod]
  split_ifs
  · exact h_coeff
  · exact sub_zero _

/-- The Frobenius congruence for `f(z) = g^♭(ϖ z)`. Let `p` be a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p`,
`ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if `p = d`, and `p`, `p²`, `p + 1`,
`1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ ≤ p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then
`q_p f(z) - f(π_p z) = π_p ϖ ^ i₀ (λ' Y ^ i₀ + ϖ ^ (q_p - 1) R)` for some `λ' ∈ 𝒪` and
`R ∈ 𝒪[[z]]`. -/
lemma exists_smul_rescale_negLogThetaPart_sub_rescale_eq {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ (l : valRingCp p) (R : (valRingCp p)⟦X⟧),
      (primeNorm d p : ℂ_[p]) • rescale ϖ C.negLogThetaPart -
          rescale (ιₚ (piPrime d p)) (rescale ϖ C.negLogThetaPart) =
        (ιₚ (piPrime d p) * ϖ ^ leastFlatDegree d p) •
          ((l : ℂ_[p]) • seriesToCp (Y ^ leastFlatDegree d p) +
            ϖ ^ (primeNorm d p - 1) • seriesToCp R) := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastFlatDegree d p
  obtain ⟨l, H, hH, h_frob⟩ : ∃ l : valRingCp p, ∃ H ∈ C.integralSeriesRing,
      (q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart =
        π • ((l : ℂ_[p]) • C.formalParam ^ i + C.formalParam ^ (i + (q - 1)) * H) :=
    C.exists_smul_negLogThetaPart_sub_rescale_eq hp
  obtain ⟨V, hV⟩ : ∃ V : (valRingCp p)⟦X⟧, seriesToCp V = rescale ϖ H :=
    C.rescale_mem_range_seriesToCp hϖ hH
  refine ⟨l, Y ^ (i + (q - 1)) * V, ?_⟩
  calc
    _ = rescale ϖ ((q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart) := by
      rw [map_sub, rescale_smul, rescale_rescale, rescale_rescale, mul_comm]
    _ = π • ((l : ℂ_[p]) • (ϖ • seriesToCp Y) ^ i +
          (ϖ • seriesToCp Y) ^ (i + (q - 1)) * seriesToCp V) := by
      simp only [h_frob, map_mul, map_add, map_pow, rescale_smul, hY, hV]
    _ = _ := by
      simp only [map_mul, map_pow, smul_pow, smul_mul_assoc]
      module

/-- The functional equation, modulo `π_p`, for the exponent `Ξ₁`. Let `p` be a prime that does not
split in `ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`,
`i₀ = leastFlatDegree d p`, `ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if
`p = d`, and `p`, `p²`, `p + 1`, `1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ = p ^ (-ρ_p)` and
`T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then there is `λ ∈ 𝒪` with
`(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ λ [z ^ n] Y ^ i₀` modulo `π_p 𝒪` for all `n`. -/
lemma exists_functional_equation_exponentSeries {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ leastFlatDegree d p)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  -- Divide the Frobenius congruence for `g^♭(ϖ z)` by `-q c_ϖ`. On the right a unit `u` appears,
  -- and the second term has the factor `ϖ ^ (q - 1)`, of norm `‖π‖`.
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastFlatDegree d p
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq0 : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_primeNorm d p).ne_bot
  have hϖ0 : ϖ ≠ 0 := ne_zero_of_norm_eq_rpow hϖ
  have hϖπ : ‖ϖ‖ ^ (q - 1) = ‖π‖ := by rw [hϖ, norm_piPrime_eq_rpow_pow]
  obtain ⟨l, R, h_scaled⟩ : ∃ (l : valRingCp p) (R : (valRingCp p)⟦X⟧),
      (q : ℂ_[p]) • rescale ϖ C.negLogThetaPart - rescale π (rescale ϖ C.negLogThetaPart) =
        (π * ϖ ^ i) • ((l : ℂ_[p]) • seriesToCp (Y ^ i) + ϖ ^ (q - 1) • seriesToCp R) :=
    C.exists_smul_rescale_negLogThetaPart_sub_rescale_eq hp hϖ.le hY
  let u : ℂ_[p] := -(π * ϖ ^ i / (q * (ϖ ^ (p + 1) / p)))
  have hu : ‖u‖ = 1 := (norm_neg _).trans (norm_piPrime_mul_pow_leastFlatDegree_div hp hϖ0 hϖπ)
  refine ⟨⟨u, hu.le⟩ * l, fun n ↦ ?_⟩
  have h_scaled_coeff : q * coeff n (rescale ϖ C.negLogThetaPart) -
      π ^ n * coeff n (rescale ϖ C.negLogThetaPart) =
        π * ϖ ^ i * (l * (coeff n (Y ^ i)).val + ϖ ^ (q - 1) * (coeff n R).val) := by
    simpa only [map_sub, map_add, coeff_smul, coeff_rescale _ π, smul_eq_mul, coeff_seriesToCp]
      using congrArg (coeff n) h_scaled
  have h_coeff : (1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val =
      u * ϖ ^ (q - 1) * (coeff n R).val := by
    simp only [exponentSeries, coeff_smul, smul_eq_mul, u]
    rw [← mul_right_inj' hq0]
    linear_combination (norm := field) -(ϖ ^ (p + 1) / p)⁻¹ * h_scaled_coeff
  calc ‖(1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val‖
    _ = ‖π‖ * ‖(coeff n R).val‖ := by
      rw [h_coeff, norm_mul, norm_mul, hu, one_mul, norm_pow, hϖπ]
    _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg π) (coeff n R).property

/-! ## Step 3: solving the functional equation -/

/-- Let `p` be non-split (`chiK d p ≠ 1`), `π_p = piPrime d p`, `q_p = primeNorm d p`, and let
`a ∈ valRingCp p` satisfy `(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ a` modulo `π_p` (through `ιₚ`) for the
exponent `Ξ₁ = C.exponentSeries ϖ`. Then `[z ^ n] Ξ₁ ≡ a` if `n > 2`, where the factor is `≡ 1`, and
if `n < leastFlatDegree d p`, where `Ξ₁` has no term of degree `n`. -/
lemma norm_coeff_exponentSeries_sub_le {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastFlatDegree d p ∨ 2 < n) {a : valRingCp p}
    (h_eq : ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) - a.val‖ ≤
      ‖ιₚ (piPrime d p)‖) :
    ‖coeff n (C.exponentSeries ϖ) - a.val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  rcases hn with hn | hn
  · simpa only [C.coeff_exponentSeries_eq_zero_of_lt hp hn, mul_zero] using h_eq
  · exact norm_sub_le_of_norm_one_sub_mul_sub_le (norm_piPrime_lt_one d)
      (norm_piPrime_pow_div_le hp hn) a.property h_eq

/-- Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d`
is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. If
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]`
by the inclusion `seriesToCp`, and `Ξ ≡ λ Y ^ (p + 1)` modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma exists_seriesToCp_eq_exponentSeries_of_inert {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • Y ^ (p + 1) := by
  have hp : chiK d p ≠ 1 := by simp [h_inert]
  have hpd_ne : p ≠ d := fun hd ↦ by simp [chiK_eq_zero_of_ramified hd] at h_inert
  have hp_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h_degree : leastFlatDegree d p = p + 1 := ite_eq_right hpd_ne
  obtain ⟨l, hl⟩ : ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ leastFlatDegree d p)).val‖ ≤ ‖ιₚ (piPrime d p)‖ :=
    C.exists_functional_equation_exponentSeries hp hϖ hY
  have h_coeff (n : ℕ) : ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • Y ^ (p + 1))).val‖ ≤
      ‖ιₚ (piPrime d p)‖ :=
    C.norm_coeff_exponentSeries_sub_le hp (by omega)
      (by simpa only [h_degree, coeff_smul, smul_eq_mul] using hl n)
  obtain ⟨Ξ, hΞ, h_dvd⟩ := exists_seriesToCp_eq_and_C_dvd_sub (π := piPrimeInt d) h_coeff
  exact ⟨Ξ, l, hΞ, h_dvd⟩

/-- Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and
`ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `[z ^ 2] Y ^ 2 ≡ 1` modulo `π_p`, and let `half` be the inverse of `2` in `𝒪`. Then
`Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion `seriesToCp`, and `Ξ ≡ λ (Y ^ 2 - z ^ 2 / 2)`
modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma exists_seriesToCp_eq_exponentSeries_of_ramified {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2)) {half : valRingCp p} (h_half : 2 * half = 1) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • (Y ^ 2 - half • X ^ 2) := by
  have h_chi : chiK d p = 0 := chiK_eq_zero_of_ramified hd
  have hp : chiK d p ≠ 1 := by simp [h_chi]
  have hq : primeNorm d p = p := by simp [primeNorm, h_chi]
  have h_degree : leastFlatDegree d p = 2 := ite_eq_left hd
  obtain ⟨l, hl⟩ : ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ 2)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
    simpa only [h_degree] using C.exists_functional_equation_exponentSeries hp hϖ hY
  suffices h_coeff : ∀ n : ℕ, ‖coeff n (C.exponentSeries ϖ) -
      (coeff n (l • (Y ^ 2 - half • X ^ 2))).val‖ ≤ ‖ιₚ (piPrime d p)‖ by
    obtain ⟨Ξ, hΞ, h_dvd⟩ := exists_seriesToCp_eq_and_C_dvd_sub (π := piPrimeInt d) h_coeff
    exact ⟨Ξ, l, hΞ, h_dvd⟩
  intro n
  rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, smul_eq_mul, smul_eq_mul]
  obtain rfl | hn := eq_or_ne n 2
  · -- In degree `2` the factor is `2`: from `2 x ≡ λ c` and `c ≡ 1` follows `x ≡ λ (c - 1 / 2)`.
    rw [ite_eq_left rfl, mul_one]
    set x : ℂ_[p] := coeff 2 (C.exponentSeries ϖ)
    set c : valRingCp p := coeff 2 (Y ^ 2)
    have h_factor : 1 - ιₚ (piPrime d p) ^ 2 / primeNorm d p = 2 := by
      rw [hq, piPrime_sq_of_ramified hd, neg_div, div_self (NeZero.ne _), sub_neg_eq_add,
        one_add_one_eq_two]
    have h_double : ‖2 * x - (l * c).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
      simpa only [h_factor] using hl 2
    have h_one : ‖(l * (1 - c)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := dvd_iff_norm_le.1 (hY_two.mul_left l)
    have h_eq : x - (l * (c - half)).val =
        half.val * ((2 * x - (l * c).val) + (l * (1 - c)).val) := by
      have h_coe : 2 * half.val = 1 := congrArg Subtype.val h_half
      push_cast
      linear_combination -(x - l * c) * h_coe
    rw [h_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) half.property).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_double h_one))
  · rw [ite_eq_right hn, mul_zero, sub_zero]
    exact C.norm_coeff_exponentSeries_sub_le hp (by omega) (hl n)

end CMLattice

section Reduction
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] [PadicPlace p]

/-- The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. -/
noncomputable abbrev reducePiPrime (d : ℕ) [PrimeSevenModEight d] :
    valRingCp p →+* valRingCp p ⧸ Ideal.span {piPrimeInt d} :=
  Ideal.Quotient.mk (Ideal.span {piPrimeInt d})

lemma reducePiPrime_eq_iff {a b : valRingCp p} :
    reducePiPrime d a = reducePiPrime d b ↔ piPrimeInt d ∣ a - b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The ring `𝒪 / π_p` is nontrivial, because `π_p` has norm less than one. -/
instance instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt : Nontrivial (valRingCp p ⧸ Ideal.span {(piPrimeInt d : valRingCp p)}) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    isUnit_integer_iff_norm_eq_one]
  exact (norm_piPrime_lt_one d).ne

/-- The ring `𝒪 / π_p` has characteristic `p`, because `π_p` divides `p`. -/
instance instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt : CharP (valRingCp p ⧸ Ideal.span {(piPrimeInt d : valRingCp p)}) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (reducePiPrime d),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact piPrimeInt_dvd_natCast d

lemma map_reducePiPrime_eq_iff {F G : (valRingCp p)⟦X⟧} :
    F.map (reducePiPrime d) = G.map (reducePiPrime d) ↔ C (piPrimeInt d) ∣ F - G := by
  simp only [PowerSeries.ext_iff, coeff_map, reducePiPrime_eq_iff, C_dvd_iff_dvd_coeff, map_sub]

open scoped _root_.Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If the powers of `q_p` are the `p ^ i` with `i ∈ I`, then `Y` reduces to `∑_{i ∈ I} z ^ p ^ i`. -/
lemma map_reducePiPrime_eq_primePowerSeries {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {I : Set ℕ} (hI : ∀ n : ℕ, (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ I, n = p ^ i) :
    Y.map (reducePiPrime d) = primePowerSeries (valRingCp p ⧸ Ideal.span {piPrimeInt d}) p I := by
  ext n
  rw [coeff_map, reducePiPrime_eq_iff.2 (hY n), primePowerSeries, coeff_mk,
    apply_ite (reducePiPrime d), map_one, map_zero]
  exact if_congr (hI n) rfl rfl

open scoped _root_.Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p ^ 2`, as for inert `p`, then `Y ^ p Y` is congruent to the product of
`∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`. -/
lemma C_dvd_pow_sub_primePowerSeries_odd_mul_even {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p ^ 2) :
    C (piPrimeInt d) ∣ Y ^ (p + 1) - primePowerSeries (valRingCp p) p {i : ℕ | Odd i} *
      primePowerSeries (valRingCp p) p {i : ℕ | Even i} := by
  have h_powers (n : ℕ) :
      (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ {i : ℕ | Even i}, n = p ^ i := by
    simp [hq, ← pow_mul, even_iff_exists_two_mul]
  rw [← map_reducePiPrime_eq_iff, map_pow, map_reducePiPrime_eq_primePowerSeries hY h_powers,
    pow_succ, primePowerSeries_even_pow, map_mul, map_primePowerSeries, map_primePowerSeries]

open scoped _root_.Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p`, as for `p = d`, then `Y ^ 2` is congruent to the square of `∑_i z ^ p ^ i`. -/
lemma C_dvd_sq_sub_primePowerSeries_univ_sq {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p) :
    C (piPrimeInt d) ∣ Y ^ 2 - primePowerSeries (valRingCp p) p Set.univ ^ 2 := by
  rw [← map_reducePiPrime_eq_iff, map_pow, map_pow, map_primePowerSeries,
    map_reducePiPrime_eq_primePowerSeries (I := Set.univ) hY fun n ↦ by simp [hq]]

/-!
## Step 4: the unit

The coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit multiple of that of `z ^ (p - 1)` in `x`, which
is a unit by `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`.
-/

/-- Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and
`p` a prime that is inert there. For `ϖ ≠ 0` the coefficient of `z ^ (p + 1)` in
`Ξ₁ = C.exponentSeries ϖ = -(p / ϖ ^ (p + 1)) g^♭(ϖ z)` has norm one. -/
lemma CMLattice.norm_coeff_exponentSeries_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p] {ϖ : ℂ_[p]}
    (h_inert : chiK d p = -1) (hϖ0 : ϖ ≠ 0) :
    ‖coeff (p + 1) (C.exponentSeries ϖ)‖ = 1 := by
  have h_exponent : coeff (p + 1) (C.exponentSeries ϖ) = -(p * coeff (p + 1) C.negLogTheta) := by
    rw [exponentSeries, coeff_smul, coeff_rescale, negLogThetaPart, congruencePart, coeff_mk,
      ite_eq_left (Nat.ModEq.refl _), smul_eq_mul]
    field
  -- Up to its constant term, `x` is the second derivative of `g`.
  have h_deriv : coeff (p - 1) (taylorVia ιₚ C.translatedX) =
      p * coeff (p + 1) C.negLogTheta * (p + 1 : ℕ) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
    have h_coeff := congrArg (coeff (k + 1)) C.derivative_derivative_negLogTheta
    rw [map_add, coeff_succ_C, zero_add, coeff_derivative, coeff_derivative] at h_coeff
    simp only [Nat.add_one_sub_one, ← h_coeff]
    push_cast
    ring
  have h_unit : ‖((p + 1 : ℕ) : ℂ_[p])‖ = 1 :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)).norm_natCast_eq_one ℂ_[p]
  calc ‖coeff (p + 1) (C.exponentSeries ϖ)‖
    _ = ‖p * coeff (p + 1) C.negLogTheta * ((p + 1 : ℕ) : ℂ_[p])‖ := by
      rw [h_exponent, norm_neg, norm_mul _ ((p + 1 : ℕ) : ℂ_[p]), h_unit, mul_one]
    _ = 1 := by rw [← h_deriv, C.norm_coeff_taylorVia_translatedX_eq_one h_inert]

lemma isUnit_of_piPrimeInt_dvd_sub {a b : valRingCp p} (ha : IsUnit a)
    (h_dvd : piPrimeInt d ∣ a - b) : IsUnit b := by
  have h_local : IsLocalHom (reducePiPrime (p := p) d) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← isUnit_map_iff (reducePiPrime d), ← reducePiPrime_eq_iff.2 h_dvd]
  exact ha.map _

end Reduction

open _root_.PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

open scoped _root_.Classical in
/-- The exponent modulo `π_p` at an inert prime. Let `p` be inert in `ℚ(√-d)`, that is,
`chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and
`ρ_p = varpiValuation d p` is `1 / (p² - 1)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by
the inclusion `seriesToCp`, and `Ξ ≡ ∑_{e odd} ∑_j λ (z ^ p ^ e z) ^ p ^ j` modulo `π_p` for a unit
`λ` of `𝒪`. -/
lemma CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣
        Ξ - ∑' x : {e : ℕ | Odd e} × ℕ, l • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      IsUnit l := by
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one (d := d) (by simp [h_inert])
  obtain ⟨Ξ, l, hΞ, hΞ_congr⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • Y ^ (p + 1) :=
    C.exists_seriesToCp_eq_exponentSeries_of_inert h_inert hϖ hTY
  set P : (valRingCp p)⟦X⟧ := primePowerSeries (valRingCp p) p {i : ℕ | Odd i} *
    primePowerSeries (valRingCp p) p {i : ℕ | Even i}
  have hY_pow_congr : PowerSeries.C (piPrimeInt d) ∣ Y ^ (p + 1) - P :=
    C_dvd_pow_sub_primePowerSeries_odd_mul_even hY (by rw [primeNorm, ite_eq_left h_inert])
  have h_dvd : PowerSeries.C (piPrimeInt d) ∣ Ξ - l • P :=
    dvd_sub_smul_of_dvd_sub hΞ_congr hY_pow_congr
  refine ⟨Ξ, l, hΞ, ?_, ?_⟩
  · rwa [(hasSum_primePowerSeries_odd_mul_even hp_ne_two l).tsum_eq]
  · -- The number `λ` is congruent to the coefficient of `z ^ (p + 1)` in `Ξ`.
    have h_coeff : coeff (p + 1) P = 1 := by
      simpa using coeff_primePowerSeries_odd_mul_even (R := valRingCp p) hp_ne_two odd_one 0
    have h_unit : IsUnit (coeff (p + 1) Ξ) := by
      rw [isUnit_integer_iff_norm_eq_one, ← coeff_seriesToCp, hΞ]
      exact C.norm_coeff_exponentSeries_eq_one h_inert (ne_zero_of_norm_eq_rpow hϖ)
    refine isUnit_of_piPrimeInt_dvd_sub (d := d) h_unit ?_
    simpa only [map_sub, coeff_smul, h_coeff, smul_eq_mul, mul_one]
      using C_dvd_iff_dvd_coeff.1 h_dvd (p + 1)

open scoped _root_.Classical in
/-- The exponent modulo `π_p` at the ramified prime. Let `p = d`, so that `π_p = piPrimeInt d` is
`√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, and
let `half` be the inverse of `2` in `𝒪`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion
`seriesToCp`, and there is `λ ∈ 𝒪` with `Ξ ≡ ∑_e ∑_j λ_{e j} (z ^ p ^ e z) ^ p ^ j` modulo `π_p`,
where `λ_{0 0} = λ / 2`, `λ_{0 j} = λ` for `j ≥ 1`, and `λ_{e j} = 2 λ` for `e ≥ 1`. -/
lemma CMLattice.exists_exponentSeries_tsum_of_ramified {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {half : valRingCp p} (h_half : 2 * half = 1) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 := by
  have h_chi : chiK d p = 0 := chiK_eq_zero_of_ramified hd
  have hp : chiK d p ≠ 1 := by simp [h_chi]
  have hq : primeNorm d p = p := by simp [primeNorm, h_chi]
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one hp
  set P : (valRingCp p)⟦X⟧ := primePowerSeries (valRingCp p) p Set.univ
  have hY_sq_congr : PowerSeries.C (piPrimeInt d) ∣ Y ^ 2 - P ^ 2 :=
    C_dvd_sq_sub_primePowerSeries_univ_sq hY hq
  have h_coeff : coeff 2 (P ^ 2) = 1 := by
    simpa using coeff_primePowerSeries_univ_sq (R := valRingCp p) hp_ne_two 0 0
  have hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2) := by
    rw [dvd_sub_comm, ← h_coeff, ← map_sub]
    exact C_dvd_iff_dvd_coeff.1 hY_sq_congr 2
  obtain ⟨Ξ, l, hΞ, hΞ_congr⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • (Y ^ 2 - half • X ^ 2) :=
    C.exists_seriesToCp_eq_exponentSeries_of_ramified hd hϖ hTY hY_two h_half
  refine ⟨Ξ, l, hΞ, ?_⟩
  rw [(hasSum_primePowerSeries_univ_sq_sub hp_ne_two h_half l).tsum_eq]
  exact dvd_sub_smul_of_dvd_sub hΞ_congr (by rwa [sub_sub_sub_cancel_right])

/-- Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of
integers of `ℚ(√-d)`, and `p` a prime that does not split there. There are `ϖ ∈ ℂ_p` with
`‖ϖ‖ = p ^ (-ρ_p)` (where `‖p‖ = p⁻¹`), series `Ξ`, `W` over the ring `𝒪 = valRingCp p` of integers
of `ℂ_p` with `Ξ(0) = 0`, and numbers `λ_{e j} ∈ 𝒪` such that `θ(ϖ z) = W exp (c_ϖ Ξ)` and
`Ξ ≡ ∑_e ∑_j λ_{e j} (z ^ p ^ e z) ^ p ^ j` modulo `π_p`. Here `θ` is the Taylor series of the theta
function of `C`, read in `ℂ_p` by the embedding `ιₚ` that `PadicPlace p` fixes,
`c_ϖ = ϖ ^ (p + 1) / p`, `exp a` is written `expSubst a`, and `e` runs over
`I_p° = partnerExponents d p`: the odd numbers, or all if `p = d`. If `p` is inert, the `λ_{e 0}`
with `e` odd are units. -/
theorem CMLattice.exists_exponent_tsum (hp : chiK d p ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (Ξ W : (valRingCp p)⟦X⟧) (l : ℕ → ℕ → valRingCp p),
      ‖ϖ‖ = p ^ (-varpiValuation d p) ∧
      constantCoeff Ξ = 0 ∧
      rescale ϖ (taylorVia ιₚ C.θ) = seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ) ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : partnerExponents d p × ℕ,
        l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      (chiK d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) := by
  -- Scale by `ϖ` so that `Y = T(ϖ z) / ϖ` is integral, and split `exp (c_ϖ Ξ₁)` off `θ(ϖ z)`.
  obtain ⟨ϖ, Y, hϖ, hTY, -, hY⟩ := C.exists_scaled_formalParam (p := p)
  obtain ⟨W, hW⟩ : ∃ W : (valRingCp p)⟦X⟧, rescale ϖ (taylorVia ιₚ C.θ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • C.exponentSeries ϖ) :=
    C.exists_rescale_theta_eq_mul_expSubst (ne_zero_of_norm_eq_rpow hϖ) hϖ.le
  have h_zero {Ξ : (valRingCp p)⟦X⟧} (hΞ : seriesToCp Ξ = C.exponentSeries ϖ) :
      constantCoeff Ξ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← ZeroMemClass.coe_eq_zero, ← coeff_seriesToCp, hΞ,
      C.coeff_exponentSeries_eq_zero_of_lt hp (leastFlatDegree_pos d p)]
  rcases ramified_or_inert hp with ⟨hd, -⟩ | ⟨-, h_inert, -⟩
  · -- Take `λ_{0 0} = λ / 2`, `λ_{0 j} = λ` for `j ≥ 1`, and `λ_{e j} = 2 λ` for `e ≥ 1`.
    have h_all : partnerExponents d p = Set.univ := by simp [partnerExponents, hd]
    have h_not_inert : chiK d p ≠ -1 := by simp [chiK_eq_zero_of_ramified hd]
    have h_coprime : p.Coprime 2 :=
      (Nat.coprime_primes Fact.out Nat.prime_two).2 (ne_two_of_chiK_ne_one hp)
    have h_two : IsUnit ((2 : ℕ) : valRingCp p) :=
      isUnit_integer_iff_norm_eq_one.2 (h_coprime.norm_natCast_eq_one ℂ_[p])
    obtain ⟨half, h_half⟩ : ∃ half : valRingCp p, 2 * half = 1 := h_two.exists_right_inv
    obtain ⟨Ξ, l, hΞ, h_dvd⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
        seriesToCp Ξ = C.exponentSeries ϖ ∧
        PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
          (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
            (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 :=
      C.exists_exponentSeries_tsum_of_ramified hd hϖ hTY hY h_half
    let coef (e j : ℕ) : valRingCp p := if e = 0 then if j = 0 then l * half else l else 2 * l
    rw [← hΞ] at hW
    refine ⟨ϖ, Ξ, W, coef, hϖ, h_zero hΞ, hW, ?_, fun h_inert ↦ absurd h_inert h_not_inert⟩
    rwa [h_all]
  · -- Take `λ_{e j} = λ`.
    obtain ⟨Ξ, l, hΞ, h_dvd, h_unit⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
        seriesToCp Ξ = C.exponentSeries ϖ ∧
        PowerSeries.C (piPrimeInt d) ∣
          Ξ - ∑' x : {e : ℕ | Odd e} × ℕ, l • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
        IsUnit l :=
      C.exists_eq_exponentSeries_dvd_sub_tsum_of_inert h_inert hϖ hTY hY
    rw [← hΞ] at hW
    refine ⟨ϖ, Ξ, W, fun _ _ ↦ l, hϖ, h_zero hΞ, hW, ?_, fun _ _ _ ↦ h_unit⟩
    rwa [partnerExponents_of_inert h_inert]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.Resolution
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Resolutions of the identity and power series in the compositions `y(μ_i z)`

This file is about families of vectors `u j` in `Eⁿ`, taken `m j` times, with
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by `InfinitePlace E × n`, where `u j`
is read as such a vector through the CM type, and about power series composed with linear forms
`μ_i z`: products of the series `θ(μ_i z)`, for the theta function `θ` of a lattice `C`, and
integral series in the `y(μ_i z)`, for the parameter `y` of the elliptic curve of `C`.

The following imported notions occur in the statements.

* `Φ w` is the complex embedding of the CM type at the infinite place `w` of `E`.
* `ιₚ` is a fixed embedding of `ℂ` into `ℂ_p`, and `valRingCp p` is the closed unit ball of `ℂ_p`.
* `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the series
  `y(μ_i z)`, where `y` is the Taylor series of the parameter `C.translatedY` of the curve.

## Main definitions and results

* `New.dagger`: the coefficients of the linear form `y† z` of a vector `y` in `Eⁿ`;
  `New.daggerForms`: the same for a family of vectors, read in `ℂ_p`.
* `New.IsResolution`: families of vectors `u j`, taken `m j` times, with
  `z = ∑ m j (u j† z) u j` (Parseval frames).
* `New.IsIntegralAbove`: elements of `E` that are integral at all places above `p`; they are
  quotients of elements of `𝓞 E` by natural numbers prime to `p`
  (`New.IsIntegralAbove.exists_mul_eq`).
* `New.CMLattice.thetaProd`: the product of copies of `θ` along linear forms.
* `New.CMLattice.rescale_thetaProd`, `New.CMLattice.rescale_mem_multiSeriesRing`: scaling the
  variables scales the linear forms in a product of copies of `θ` and in an integral series in
  copies of the parameter.
* `New.CMLattice.pderiv_mem_multiSeriesRing`: for integral linear forms, partial derivatives
  preserve the ring of such series.

## Relation to the literature

A resolution of the identity is a Parseval frame.
-/

/-! ## Resolutions of the identity, integrality above a prime, and products of theta series -/

/-! ## Scaling and derivatives of series composed with linear forms -/

section ThetaRing

open _root_.MvPowerSeries

namespace New

section LinearForms
variable {R X : Type} [CommRing R]

/-- Scaling every variable by `a` in the power series `g.subst (linearSeries c)`, i.e. `g` evaluated
at the linear form `∑ c_i z_i`, gives `g.subst (linearSeries (a • c))`. -/
lemma rescale_subst_linearSeries_eq_subst_smul [Fintype X] (a : R) (c : X → R) (g : PowerSeries R) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = g.subst (linearSeries (a • c)) := by
  rw [rescale_subst_linearSeries_eq_mul]
  rfl

end LinearForms

namespace CMLattice

/-- Scaling all variables of the product by `a` multiplies each linear form `μ_i` by `a`. -/
lemma rescale_thetaProd {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I X : Type} [Fintype I] [Fintype X] (a : ℂ_[p]) (μ : I → X → ℂ_[p]) (m : I → ℕ) :
    rescale (fun _ : X ↦ a) (C.thetaProd μ m) = C.thetaProd (a • μ) m := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X]

/-- Let `d` be any natural number and `C` a lattice in `ℂ` that is stable under the ring of integers
of `ℚ(√-d)`, with a point `t` of order two. Let `y` be the Taylor series at `0`, read in `ℂ_p`, of
the function `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁ ^ 2 = 12 ℘(t)`,
so that `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the
`y(μ_i z)`. If `H(z)` is such a series in the `y(μ_i z)`, then `H(a z)` is such a series in the
`y((a μ_i) z)`. -/
lemma rescale_mem_multiSeriesRing {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]} (a : ℂ_[p])
    (hH : H ∈ C.multiSeriesRing μ) :
    rescale (fun _ : X ↦ a) H ∈ C.multiSeriesRing (a • μ) := by
  -- Write `H` as `G(y(μ_i z))`; then `H(a z)` is `G(y((a μ_i) z))`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  refine C.mem_multiSeriesRing_iff.2 ⟨G, ?_⟩
  have h_rescale (i : I) : rescale (fun _ : X ↦ a)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
        (taylorVia ιₚ C.translatedY).subst (linearSeries ((a • μ) i)) := by
    rw [rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]
  rw [rescale_eq_subst, subst_comp_subst_apply (C.hasSubst_translatedY_subst μ) (.smul_X _)]
  simp only [← rescale_eq_subst, h_rescale]

/-- For linear forms `μ_i` with coefficients of norm at most one, partial derivatives preserve the
ring `C.multiSeriesRing μ` of power series with integral coefficients in the `y(μ_i z)`. Here `d`
is a prime congruent to `7` modulo `8`, the lattice `C` is stable under the ring of integers of
`ℚ(√-d)`, and `y` is the Taylor series of the parameter `C.translatedY` of its elliptic curve. -/
lemma pderiv_mem_multiSeriesRing [PrimeSevenModEight d]
    {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}
    (hμ : ∀ (i : I) (x : X), ‖μ i x‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) (x : X) :
    _root_.MvPowerSeries.pderiv _ x H ∈ C.multiSeriesRing μ := by
  -- Write `H` as `G(y(μ_i z))` for an integral series `G`. By the chain rule it is enough to
  -- treat the derivatives of `G` and of each `y(μ_i z)`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [pderiv_subst (C.hasSubst_translatedY_subst μ)]
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · exact C.mem_multiSeriesRing_iff.2 ⟨_root_.MvPowerSeries.pderiv _ i G, by rw [map_pderiv]⟩
  · -- The derivative of `y` lies in the ring `C.integralSeriesRing` of integral series in `y`.
    rw [pderiv_subst_linearSeries]
    exact C.smul_mem_multiSeriesRing (hμ i x) (subst_mem_multiSeriesRing μ
      (C.derivative_mem_integralSeriesRing C.isSeriesGenerator_translatedY.generator_mem) i)

end CMLattice

end New

end ThetaRing
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.TwistedLattice
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Real _root_.Submodule _root_.InnerProductSpace _root_.ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

end PrimePadicIso

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftLawsModuloN
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Direct and mirror data modulo `N`, and the operator `Up`

Let `P` contain one place of each conjugate pair above the split prime `N` of the CM field `E`. A
marked lattice at `P` is a lattice `L` with a vector `ε` of `L / N L` that is non-zero at every
place. Everything here is written in a basis of `L` whose last vector lifts `ε`, at all places of
`P` at once:
* the stabiliser of `(L, ε)` is `mirabolic`, and `diagNInv` takes `L` to `L⁺ = L + 𝒪 ε / N`;
* the direct datum `1[S L ⊆ L', S ε = ε']` is `directDatum`; in bases of `L⁺` and `L'⁺` it is
  `lastRowDatum`;
* the mirror datum `1[S L ⊆ L'⁺] ψ_N (u' (S ε))`, where `u'` is the linear form on `L'⁺` with kernel
  `L'` and `u' (ε' / N) = 1`, is `mirrorDatum` in bases of `L` and `L'⁺`;
* the operator `Up`, which replaces `L` by `L⁺` and sums against `ψ_N` over the primitive vectors
  with unit last entry, is `upOperator`.

A `LiftLaw` records how a lift depends on its datum. On ramified vectors the following hold. A
mirror lift, moved by `diagNInv`, is `Up` after a direct lift, and `Up` moves through a direct lift
up to the factor `γ` of its law. A glued double lift is the number of primitive vectors times a
mirror lift after a direct lift; hence, moved by `diagNInv`, it is a scalar times two direct lifts
after `Up`. So a chain of glued double lifts is a scalar times a chain of direct lifts after a power
of `Up`.

Notions from other files:
* `FinPlace E` is the set of finite places of `E`, `star w` the conjugate place, `LocField w` the
  completion `E_w` with valuation `v` (integral means `v x ≤ 1`) and `ResField w` its residue field.
* `LocProd P` is the product of the `E_w` over `w ∈ P`, and `O` is its ring of integers.
* `stdLattice.selfDualAddChar E` is the additive character of the finite adeles `𝔸f E` fixed by the
  Weil data.
* `liftIntegralFn r f` is `S ↦ f (r S)` on integral matrices `S` and zero elsewhere.
* `compUpTo f j` is the composite `f (j - 1) ∘ ⋯ ∘ f 0` of a chain of linear maps.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.MulAction _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.SemilocalField _root_.Valued _root_.WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

/-- `P` consists of one place of each pair `w, w̄` above `N`; these places are unramified of degree
one. -/
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) : Prop where
  /-- The conjugate of a place in `P` is not in `P`; in particular the places in `P` are split. -/
  star_notMem : ∀ w ∈ P, star w ∉ P
  /-- The residue field at each place in `P` has `N` elements. -/
  q_eq : ∀ w ∈ P, w.q = N
  /-- `N` is a uniformiser at each place in `P`. -/
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  /-- The places above `N` are those in `P` and their conjugates. -/
  natCast_mem_iff (w : FinPlace E) : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P

/-- The finite adele that is `y w / N` at `w ∈ P`, with `y w` read in `[0, N)`, and `0`
elsewhere. -/
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : 𝔸f E := adeleOfLocal P fun w : P ↦ (y w).val / N

open scoped _root_.Classical in
omit [Fact N.Prime] in
@[simp] lemma residueOverN_apply (y : P → ZMod N) (w : FinPlace E) :
    residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N : LocField w) else 0 := rfl

variable [WeilData E]

namespace IsSplitLevel

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- The residue field at a place of `P` is `ℤ / N`. -/
def residueEquiv (w : P) : ResField w.1 ≃+* ZMod N :=
  letI : Fintype (ResField w.1) := Fintype.ofFinite (ResField w.1)
  (ZMod.ringEquivOfPrime (ResField w.1) Fact.out (by simp [← card_ResField, ← Λ.q_eq w])).symm

/-- Reduction modulo `N` of the integers at `P`. -/
def reduction : O (F := LocProd P) →+* (P → ZMod N) :=
  RingHom.pi fun w : P ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

section

omit [WeilData E]

/-- A function of matrices modulo `N`, as a function of integral matrices at `P`, extended by
zero. -/
@[simps! -isSimp] abbrev liftFn :
    (Matrix n' n (P → ZMod N) → ℂ) →ₗ[ℂ] Matrix n' n (LocProd P) → ℂ :=
  liftIntegralFn Λ.reduction

end

/-! ## The direct datum in terms of valuations -/

/-! ## The stabilisers fix the direct and the mirror datum -/

/-! ## The operator `Up` -/

/-! ## Cutting a datum into pieces, and consequences of the lift law -/

end IsSplitLevel

end

/-! ## Chains of lifts -/

end New

end
end GRHReadable
end


