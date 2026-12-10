-- Prove2me | Definitions.hex_34.hex_37.Def_GRHReadableT031
-- name    : GRHReadableT031
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:10:56.714117+00:00
-- url     : https://prove2.me/theorems/34371f1b-1b27-5632-a2fd-9940ec47335a
-- title:
--   Definitions bundle GRHReadableT031 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 52 declarations of that development: 16 definitions, 2 inductive types or structures, 4 instances and 30 theorems. The definitions and types are `GRHReadable.New.Hall.IsCuspidal`, `GRHReadable.New.Hall.blockAverage`, `GRHReadable.New.Hall.rankInner`, `GRHReadable.New.Hall.skew`, `GRHReadable.New.IsCentralProj`, `GRHReadable.New.IsChar`, `GRHReadable.New.IsExpansionFamily`, `GRHReadable.New.IsFaithfulMulChar`, `GRHReadable.New.IsIrreducibleChar`, `GRHReadable.New.IsTameGenerator`, `GRHReadable.New.blockRepresentation`, `GRHReadable.New.blockTriangularEnd`, `GRHReadable.New.conjCount`, `GRHReadable.New.denominator`, `GRHReadable.New.induceClassFn`, `GRHReadable.New.squareCorner`, `GRHReadable.New.squareIndex`, `GRHReadable.New.virtualChars`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.Local.ArtinMap`, `Lib.ClassField.Places.DecompositionCyclotomic`, `Lib.ClassField.Places.TameInertia`, `Lib.General.Groups.CharacterTheory`, `Lib.General.NumberTheory.SUnitsAndClassNumber`, `Lib.LocalGL.Green.CuspidalFunctions`, `Lib.LocalGL.Green.HallAlgebra`, `Lib.LocalGL.Green.TauFunctions`, `Lib.LocalGL.Shintani.CosetRootChoice`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.Shimura.AbelianScheme.IsogenyFlatness`, `Lib.Shimura.AbelianScheme.Pairings`, `Lib.Shimura.AbelianScheme.TangentCoordinates`, `Lib.Shimura.ThetaGroup`, `Lib.Shimura.ThetaModuli.FlatClosure`, `Lib.Shimura.Uniformisation.AdelicFrames`, `New.Spanning.MainTerm.Frequencies`.
--
--   **Imports.** It imports the bundles `GRHReadableT013`, `GRHReadableT014`, `GRHReadableT015`, `GRHReadableT016`, `GRHReadableT017`, `GRHReadableT019`, `GRHReadableT020` and `GRHReadableT021` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT042` and `GRHReadableT043`; the statements `GRHReadable.New.DescendsTo.card_mul_classInner`, `GRHReadable.New.DescentPair.normSqAt_starProjection_le`, `GRHReadable.New.Hall.classInner_evalGL`, `GRHReadable.New.IsChar.exists_classInner_eq`, `GRHReadable.New.IsChar.isClassFunction`, `GRHReadable.New.IsChar.mem_virtualChars`, `GRHReadable.New.IsIrreducibleChar.extend_semidirect`, `GRHReadable.New.IsLabel.isIrreducibleChar_labelChar`, `GRHReadable.New.exists_isChar_descendsTo_labelChar`, `GRHReadable.New.exists_rankInner_labelChar_eq_finMean`, `GRHReadable.New.greenTau_eq`, `GRHReadable.New.isClassFunction_of_mem_virtualChars`, `GRHReadable.New.labelChar_degree_bounds`, `GRHReadable.New.rankInner_greenCuspidal_mulMoebius`, `GRHReadable.New.rankInner_labelChar`, `GRHReadable.New.rankInner_labelChar_mul_constOne`, `GRHReadable.New.rankPart_labelChar` and `GRHReadable.New.skew_greenTau_labelChar_eq_zero`; the proofs of `GRHReadable.New.Data.log_classNumber_le`, `GRHReadable.New.Hall.classInner_evalGL`, `GRHReadable.New.IsChar.exists_classInner_eq`, `GRHReadable.New.IsChar.isClassFunction`, `GRHReadable.New.IsChar.mem_virtualChars`, `GRHReadable.New.exists_rankInner_labelChar_eq_finMean`, `GRHReadable.New.isClassFunction_of_mem_virtualChars`, `GRHReadable.New.rankInner_greenCuspidal_mulMoebius` and `GRHReadable.New.rankPart_labelChar`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014
import Definitions.hex_31.hex_93.Def_GRHReadableT015
import Definitions.hex_60.hex_ea.Def_GRHReadableT016
import Definitions.hex_8f.hex_d6.Def_GRHReadableT017
import Definitions.hex_ed.hex_25.Def_GRHReadableT019
import Definitions.hex_20.hex_40.Def_GRHReadableT020
import Definitions.hex_50.hex_11.Def_GRHReadableT021

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable [IsTotallyComplex E] [PlaceEmbedding E]

/-! ### Norm and trace through the chosen embeddings -/

/-- For a nonzero algebraic integer `y` of a totally complex field, the product of the `‖Φ v y‖`
over the infinite places `v` is at least one; `Φ v` is the chosen embedding at `v`. -/
lemma one_le_prod_norm_Φ {y : E} (hy_int : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ v : InfinitePlace E, ‖Φ v y‖ := by
  -- the square of the product is the absolute value of the norm, a nonzero integer
  obtain ⟨z, rfl⟩ : ∃ z : 𝓞 E, (z : E) = y := ⟨⟨y, hy_int⟩, rfl⟩
  have h_norm : (1 : ℝ) ≤ |(Algebra.norm ℚ (z : E) : ℝ)| := by
    rw [← coe_norm_int]
    exact_mod_cast one_le_abs (norm_ne_zero_iff.2 (by simpa using hy))
  rwa [abs_norm_eq_prod_norm_sq, prod_pow, one_le_sq_iff₀ (by positivity)] at h_norm

/-! ### The annihilator of the rational points -/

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
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

section QuasiReflection

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n] [DecidableEq n]
  (O : Subring R) (X : Matrix n k R) [StarRing R] {J : Matrix n n R}

/-- The involution of a local ring induces an involution of its residue field. -/
noncomputable instance instStarRingResidueField_solutions [IsLocalRing R] : StarRing (ResidueField R) where
  star := ResidueField.mapEquiv starRingAut
  star_involutive := by simp [Function.Involutive, residue_surjective.forall]
  star_mul := by simp [mul_comm]
  star_add := by simp

end New

end QuasiReflection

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
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia

This file studies decomposition and inertia groups of valuation subrings in a Galois group, and the
values of cyclotomic characters at Frobenius elements and on inertia groups. For a valuation subring
`A` of `Ω`, `New.decompGroup Γ A` is the stabiliser of `A`. `New.inertiaGroup Γ A` consists of the
elements of `New.decompGroup Γ A` that act trivially modulo the maximal ideal.
`New.cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ` and `New.cyclotomicChar Ω l : Γ →* ℤ_[l]ˣ` give the
action on the `N`-th roots of unity and on the roots of unity of `l`-power order, and
`New.IsFrob A q σ` says that `σ` preserves `A` and acts as `x ^ q` modulo its maximal ideal.

## Main definitions and results

* `New.cyclotomicCharMod_eq_iff`: the value at `g` is `a` iff `g • ζ = ζ ^ a` whenever `ζ ^ N = 1`.
* `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.cyclotomicChar_eq`: the value at a Frobenius for
  `q` is `q`, away from `N` or `l`; the case `q = 1` is inertia. The reason is
  `New.eq_of_val_sub_lt_one`: distinct `N`-th roots of unity stay distinct modulo the maximal ideal.
* `New.cyclotomicCharMod_surjective`: for the Galois group of `New.Ω` over `ℚ`, the character modulo
  `N` is onto.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group

Here `Γ` is the Galois group of `Ω / K` (`New.IsProGalois`) and `A` is a valuation subring of `Ω`.
-/

/-!
## Cyclotomic characters modulo N and ℓ-adic at Frobenii and inertia

Here a group `Γ` acts on a field `Ω` by ring automorphisms. `A N = 1` says that `N` is a unit of
`A`.
-/

namespace New

open _root_.Function _root_.NeZero _root_.ZMod _root_.HasEnoughRootsOfUnity _root_.PadicInt _root_.Units _root_.rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

/-- If `M ∣ N`, the kernel of the character modulo `N` lies in that of the character modulo `M`. -/
lemma cyclotomicCharMod_eq_one_of_dvd (h_dvd : M ∣ N) (h_one : cyclotomicCharMod Ω N g = 1) :
    cyclotomicCharMod Ω M g = 1 := by
  simpa using cyclotomicCharMod_eq_of_dvd (a := 1) h_dvd (by simp [h_one])

/-! ### The `l`-adic character -/

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

/-! ### Roots of unity and the cyclotomic field -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness

`G_p` is the absolute Galois group of `ℚ_p`, and `O_C` is the ring of integers of `ℂ_p`. Fontaine's
ring `A_inf = W(O^♭)` is built from the tilt `O^♭` of `O_C`, together with Fontaine's map
`θ : A_inf → O_C`, the Frobenius `φ`, and an action of `ℕ × G_p`.

## Main definitions and results

* `New.Period.OFlat`, `New.Period.CFlat`: the tilt O^♭ of O_C and its fraction field;
  `New.Period.Ainf`, `New.Period.WittCFlat`: their rings of Witt vectors; `New.Period.theta`:
  Fontaine's θ : A_inf → O_C.
* `New.Period.epsPow`: a homomorphism s ↦ ε^s from ℚ to O^♭ that untilts to primitive roots of
  unity; `New.Period.tau` = [ε^(1/p)] − 1, `New.Period.mu` = [ε] − 1, `New.Period.xi` with ξ τ = μ.
* `New.Period.FrobGal` = ℕ × G_p acts on O^♭ and A_inf, (n, g) as φⁿ g. Groups acting on O^♭ also
  act on C^♭ and W(C^♭). `New.Period.frobEnd` is φ.
* `New.Period.theta_eq_zero_iff_xi_dvd`: the kernel of `θ` is generated by `ξ`.
* `New.Period.mu_dvd_of_theta_frobEnd`: `μ` divides every element killed by all `θ φ ^ j`.
  `New.Period.tau_dvd_of_theta_frobEnd` gives the same for `τ` when only `j ≥ 1` is assumed.
* `New.Period.Ainf.isAdicComplete_span_pair`: `A_inf` is adically complete for the ideal of any two
  non-units.

Notions from other files:
* `New.actionOfHoms`: The action of a monoid M on a ring B by ring endomorphisms given by a family
  f(m) with f(1) the identity and f(ab) = f(a)∘f(b).
* `New.Variety.tiltMap`: For a ring homomorphism f: R → R', the induced ring homomorphism between
  the inverse limits of R/p and R'/p along x ↦ x^p.
* `New.shiftDiff`: For π in R, the operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in an R-module.
* `New.Variety.IsAbsIntegrallyClosed`: A ring is absolutely integrally closed if every monic
  polynomial of positive degree over it has a root.
* `PreTilt.untilt`: The multiplicative map x ↦ x^♯ from the tilt of a ring R to R.
* `New.ThePrime p`: The class saying that the natural number p is prime.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Fontaine's ring A_inf from the tilt of O_C, with Frobenius and Galois actions -/

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.ZMod _root_.GRHReadable.Set _root_.Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

variable {c a δ y : Ainf}

open _root_.GRHReadable.New.Period.Ainf _root_.Multiplicative

/-- `A_inf = W(O^♭)` acts faithfully on `W(C^♭)`, as `O^♭` embeds in its fraction field `C^♭`. -/
instance instFaithfulSMulAinfWittCFlat : FaithfulSMul Ainf WittCFlat := by
  simpa [faithfulSMul_iff_algebraMap_injective, algebraMap_toAlgebra] using
    map_injective _ (IsFractionRing.injective OFlat CFlat)

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-! ### Primes and adic completeness of `A_inf` -/

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

/-! ### Periods and crystalline cocycles -/

/-! ### Weil pairs and potentially crystalline representations -/

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearMap

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

-- A shortcut instance: without it, the instance searches for `FaithfulSMul Ainf _` in later files
-- do not finish.
open scoped _root_.Classical in
/-- The ideals of `OFlat` (the tilt `O^♭`) are linearly ordered. -/
noncomputable instance instLinearOrderIdealOFlat : LinearOrder (Ideal OFlat) := by infer_instance

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-! ### The tame theorem -/

omit hπ [TopologicalSpace Γ] in
/-- A `q`-Frobenius normalises inertia: it stabilises `A`, so it conjugates inertia into itself. -/
lemma IsFrob.conj_mem_inertiaGroup {q : ℕ} {φ : Γ} (hφ : IsFrob A q φ) (s : inertiaGroup Γ A) :
    φ * s * φ⁻¹ ∈ inertiaGroup Γ A := by
  have h_conj := s.property.conj φ
  open _root_.Pointwise in rw [MulAction.mem_stabilizer_iff.mp hφ.1] at h_conj
  exact h_conj

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

/-- An element `γ` of the inertia group of `A` is a tame generator: for every `n` that is a unit at
`A` (prime to the residue characteristic) it multiplies an `n`-th root `y` of a uniformiser `π` of
`K` by a primitive `n`-th root of unity. -/
def IsTameGenerator [Algebra K Ω] {A : ClosurePlace} (γ : inertiaGroup Gal(Ω/K) A) : Prop :=
  ∀ n : ℕ, A.valuation n = 1 → ∃ (π : Kˣ) (y : Ω),
    IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of finite groups: averages, virtual characters and central projections

This file sets up the character theory of a finite group `G` that is used for the characters of
`GL n` over a finite field. From Wedderburn's theorem it derives criteria for irreducibility.

## Main definitions and results

* `New.IsIrreducibleChar`: characters of norm one that satisfy the convolution identity with every
  class function.
* `New.virtualChars S G`: the `S`-span of the characters, a subalgebra of `G → ℂ`; for `S = ℤ` these
  are the virtual characters, for `S = ℕ` the characters (`New.isChar_of_mem_virtualChars`).
* `New.IsCentralProj`: central idempotents e of the group algebra ℂ[H] of any group H. Their
  coefficients are class functions; 1 − e, the image of e under a ring endomorphism of ℂ and tensor
  products are again central idempotents.
* `New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast`,
  `New.IsClassFunction.mem_virtualChars`, `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul`:
  criteria for a class function `f` to be an irreducible character, for `f` to be a combination of
  characters with coefficients in a given semiring, and for an element of `ℂ[G]` to be recovered
  from its product with `New.groupAlgElem f`. They are collected in
  `New.isIrreducibleChar_and_mem_virtualChars_and_exists_mul`.
* `New.IsCentralProj.isChar_card_mul_coeff`: for a central idempotent `e` of `ℂ[G]`, the function
  `g ↦ |G| · e(g)` is a character. Its pairing with any character is the rank of an idempotent, so a
  natural number. It is the character of a representation of dimension at most `|G|`
  (`New.IsCentralProj.exists_character_eq_and_finrank_le_card`), so the coefficients of `e` have
  norm at most `1` (`New.IsCentralProj.norm_coeff_le_one`).
* `New.IsCentralProj.self_adjoint`, `New.IsCentralProj.sum_norm_sq_conv_le`: a central idempotent of
  `ℂ[G]` acts self-adjointly for every `G`-invariant form that is sesquilinear for `σ⁻¹ ∘ conj ∘ σ`,
  complex conjugation transported along an automorphism `σ` of `ℂ`. So it acts as an orthogonal
  projection in every unitary representation. Hence convolution with it does not increase `ℓ²`
  norms.
-/

noncomputable section

/-!
## Averages, inner products, characters and group algebra elements

The basic definitions: `New.finMean`, `New.classInner`, `New.groupAlgElem` (a function `f` as the
element `∑ g, f g • g` of the group algebra), `New.IsChar`, `New.IsClassFunction` and
`New.IsIrreducibleChar`.
-/

namespace New

variable {G : Type*} [Group G] [Finite G] (f h : G → ℂ)

/-- The function f : G → ℂ is the character of a finite-dimensional complex representation
of G. -/
def IsChar : Prop := ∃ V : FDRep ℂ G, V.character = f

/-- The function `f` is an irreducible character, in the following form: (a) `f` is a character,
(b) its norm `New.classInner f f` is `1`, and (c) for every class function `h` and every `y`,
`f 1 * finMean (t ↦ conj (f t) * h (t * y)) = classInner f h * f y`. Clause (c) says that `h`
acts by a scalar in the representation. The lemma
`New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast` gives a criterion for all three
clauses. -/
def IsIrreducibleChar : Prop :=
  IsChar f ∧ classInner f f = 1 ∧
  ∀ h : G → ℂ, IsClassFunction h → ∀ y : G,
    f 1 * finMean (fun t ↦ starRingEnd ℂ (f t) * h (t * y)) = classInner f h * f y

end New

namespace New

/-!
## Averages of complex functions on finite sets

`New.finMean f` is the mean of a complex function on a finite type.
-/

/-!
## Characters and the algebra of virtual characters

* `New.IsChar.exists_sum_addChar_zpowers`: on a cyclic subgroup a character is a sum of linear
  characters; hence `New.IsChar.apply_inv`, `New.IsChar.isIntegral`, `New.IsChar.norm_apply_le` and
  `New.IsChar.star`.
-/

section VirtualCharacters

open _root_.ComplexConjugate _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.LinearMap _root_.IsMulCommutative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

/-! ### The algebra spanned by the characters -/

/-- The product of two characters is a character, that of the tensor product. -/
lemma IsChar.mul (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ * ψ) := by
  obtain ⟨V, rfl⟩ := hχ
  obtain ⟨W, rfl⟩ := hψ
  exact ⟨CategoryTheory.MonoidalCategory.tensorObj V W, FDRep.char_tensor V W⟩

lemma isChar_monoidHom (l : G →* ℂ) : IsChar l :=
  -- the one-dimensional representation in which `g` acts as multiplication by `l g`
  ⟨.of (.comp MonoidHom.smulOneHom l), funext fun g ↦ Algebra.trace_self_apply (l g)⟩

variable (S G) in
/-- For a group G and a commutative semiring S with ℂ an S-algebra, the S-subalgebra of functions
G → ℂ spanned over S by the characters of G. -/
def virtualChars : Subalgebra S (G → ℂ) :=
  (span S {f : G → ℂ | IsChar f}).toSubalgebra
    -- the constant `1` is the trivial character
    (subset_span (isChar_monoidHom 1))
    -- a product of characters is a character, and multiplication is bilinear
    (BilinMap.apply_apply_mem_of_mem_span (span S {f : G → ℂ | IsChar f}) {f : G → ℂ | IsChar f}
      {f : G → ℂ | IsChar f} (LinearMap.mul S (G → ℂ)) fun _ hχ _ hψ ↦ subset_span (hχ.mul hψ))

/-! ### Properties of a character -/

end VirtualCharacters

/-!
## Central projections of group algebras and their tensor products

* `New.piTensorElem`: the tensor product ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i], for a finite
  index type ι. If every x_i is a central idempotent, so is ⊗ x_i
  (`New.IsCentralProj.piTensorElem`).
* `New.piTensorElem_apply_eq_zero`, `New.piTensorElem_mul_eq_zero`: a tensor product kills a vector,
  or another tensor product, as soon as one factor does.
-/

section CentralProjections

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.Representation _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {G : ι → Type _} [∀ i : ι, Group (G i)] [∀ i : ι, Finite (G i)] {H : Type*} [Group H]
  {x : ∀ i : ι, ℂ[G i]} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ H V) {e : ℂ[H]} {ρ : Representation ℂ (∀ i : ι, G i) V}

/-- `e` is a central idempotent of the complex group algebra `ℂ[H]` of a group `H`: it is
idempotent and its coefficients form a class function. -/
def IsCentralProj (e : ℂ[H]) : Prop := IsIdempotentElem e ∧ IsClassFunction e.coeff

end CentralProjections

/-!
## Irreducibility criteria and expansion of class functions

* `New.sum_mul_trace_block_eq_card_mul`, `New.classInner_eq_sum_of_eq_sum`: the trace computation
  behind the expansion of a class function in the block characters, and Parseval's identity.
* `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff`: `∑ g, conj (χ g) • g` acts as zero in `ρ` iff
  `χ` is orthogonal to the character of `ρ`. `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero` is a
  sufficient condition for `∑ g, χ (i g * s) • g` to act as zero, `i` a group homomorphism.
-/

section IrreducibleCharacters

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.Representation

attribute [local instance low] Fintype.ofFinite

variable {G H V : Type*} [Group G] [Finite G] [Group H] {χ f : G → ℂ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ G V}
  (Z : Type*) [CommSemiring Z] [Algebra Z ℂ]

section Blocks

variable {n : ℕ} {d : Fin n → ℕ} (e : ℂ[G] ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

/-- If `e` identifies `ℂ[G]` with a product of matrix algebras, `G` acts on column vectors through
the `i`-th block. -/
def blockRepresentation (i : Fin n) : Representation ℂ G (Fin (d i) → ℂ) :=
  (lift ℂ _ G).symm (toLinAlgEquiv'.toAlgHom.comp ((Pi.evalAlgHom ℂ _ i).comp e.toAlgHom))

end Blocks

/-- A finite family `χ i` of characters of a finite group `G` in which every class function expands.
The brackets `⟨ , ⟩` denote the inner product `New.classInner`. -/
structure IsExpansionFamily {ι : Type*} [Fintype ι] (χ : ι → G → ℂ) : Prop where
  /-- Each `χ i` is a character. -/
  isChar (i : ι) : IsChar (χ i)
  /-- Each `χ i` has positive degree. -/
  re_apply_one_pos (i : ι) : 0 < (χ i 1).re
  /-- For a class function `φ`, `χ i 1 * ⟨χ i, φ (· * y)⟩ = ⟨χ i, φ⟩ * χ i y` for all `y`. -/
  mul_classInner_translate {φ : G → ℂ} (hφ : IsClassFunction φ) (i : ι) (y : G) :
    χ i 1 * classInner (χ i) (fun x : G ↦ φ (x * y)) = classInner (χ i) φ * χ i y
  /-- A class function `φ` is the sum of the `⟨χ i, φ⟩ • χ i`. -/
  eq_sum {φ : G → ℂ} (hφ : IsClassFunction φ) : φ = ∑ i : ι, classInner (χ i) φ • χ i

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.SUnitsAndClassNumber
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal ideal powers, S-units and a class number bound

For every ideal `I` of a ring of integers of a number field some power `I ^ n` with `n ≠ 0` is
principal. For ideals of norm greater than 1 the generators can be chosen large at every complex
embedding.

## Main definitions and results

* `New.ThetaTori.exists_pow_eq_span_inv_lt`: for an ideal of norm greater than 1, some power is
  principal with a non-unit generator of arbitrarily large absolute value at every complex
  embedding.
* `New.SUnit.dirichlet_unit_theorem`: for a finite set `S` of finite places of a number field `K`,
  the `S`-units are finitely generated of rank `#S + #(infinite places) - 1`. This follows from
  Mathlib's unit theorem and the finiteness of the class number, in the form
  `New.exists_valuation_eq_exp_mul`. Valuations are multiplicative, with values in `ℤᵐ⁰`, and a
  uniformiser has valuation `exp (-1)`.
* `New.eq_zero_of_forall_norm_lt_one`: an algebraic integer of absolute value below `1` at every
  infinite place is `0`. Here `Φ v`, from an instance of `New.PlaceEmbedding`, is a chosen complex
  embedding that induces the infinite place `v`.
* `New.classNumber_le`: a number field of degree `n` and discriminant `d` has class number at most
  `(2 ^ n * |d|) ^ (n + 1)`.

Minkowski's bound is at most `2 ^ n * |d|` (`New.minkowski_bound_le_two_pow_mul_discr`), so each
class has an integral ideal of norm `k ≤ 2 ^ n * |d|` as a member. Such an ideal is generated by
`k` and one more element, and the proof counts the possible pairs.

* `New.conj_mem_quadInt`: for a prime `d ≡ 7` mod `8`, the ring `New.quadInt d`, the image of the
  ring of integers of ℚ(√−d) in ℂ, is stable under complex conjugation.

## Relation to the literature

Dirichlet's `S`-unit theorem is deduced from the unit theorem in Mathlib, and the class number bound
is a crude explicit form of the finiteness of the class number, deduced from Minkowski's bound in
Mathlib.
-/

/-! ## Principal powers of ideals of a ring of integers -/

/-! ## Generators of ideal powers large at every complex embedding -/

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

/-! ## Dirichlet's S-unit theorem -/

/-! ## Nonzero algebraic integers are large at some infinite place -/

/-! ## A crude upper bound for the class number -/

section ClassNumberBound

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat

/-- For a number field of degree `n` and discriminant `d`, Minkowski's bound on the norm of an ideal
in a given class is at most `2 ^ n * |d|`. -/
lemma New.minkowski_bound_le_two_pow_mul_discr (F : Type*) [Field F] [NumberField F] :
    (4 / π) ^ InfinitePlace.nrComplexPlaces F *
        ((finrank ℚ F) ! / (finrank ℚ F : ℝ) ^ finrank ℚ F * √|(discr F : ℝ)|) ≤
      2 ^ finrank ℚ F * |(discr F : ℝ)| := by
  set n : ℕ := finrank ℚ F
  have h_places : InfinitePlace.nrComplexPlaces F ≤ n := by
    grind [InfinitePlace.card_add_two_mul_card_eq_rank F]
  have h_pi : 4 / π ≤ 2 := (div_le_iff₀ pi_pos).2 (by linarith [two_le_pi])
  have h_factorial : (n ! : ℝ) / (n : ℝ) ^ n ≤ 1 :=
    div_le_one_of_le₀ (mod_cast factorial_le_pow n) (by positivity)
  have h_discr : √|(discr F : ℝ)| ≤ |(discr F : ℝ)| :=
    sqrt_le_self_iff.2 (mod_cast Or.inr (Int.one_le_abs (discr_ne_zero F)))
  grw [h_pi, h_factorial, h_discr, one_mul, pow_le_pow_right₀ one_le_two h_places]

/-- A number field of degree `n` and discriminant `d` has class number at most
`(2 ^ n * |d|) ^ (n + 1)`.

This is a crude consequence of Minkowski's bound on the smallest norm of an integral ideal in each
ideal class. -/
lemma New.classNumber_le (F : Type*) [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1) := by
  -- By Minkowski each class holds an ideal `I` of norm `k ≤ B`, and `I = (k, α)` where only `α`
  -- modulo `k` matters. There are at most `B * B ^ n` pairs `(k, α mod k)`.
  set n : ℕ := finrank ℚ F
  set B : ℕ := 2 ^ n * (discr F).natAbs with hB
  have hk_ne_zero (k : Ioc 0 B) : (k : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 k.2.1.ne'
  have (k : Ioc 0 B) : Finite (𝓞 F ⧸ span {(k : 𝓞 F)}) :=
    finiteQuotientOfFreeOfNeBot _ (by simp [hk_ne_zero k])
  -- `cls (k, α mod k)` is the class of the ideal `(k, α)`.
  let cls (x : Σ k : Ioc 0 B, 𝓞 F ⧸ span {(k : 𝓞 F)}) : ClassGroup (𝓞 F) :=
    .mk0 ⟨span {↑x.1} ⊔ span {x.2.out},
      mem_nonZeroDivisors_of_ne_zero (by simp [hk_ne_zero x.1])⟩
  have h_surj : cls.Surjective := fun C ↦ by
    obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
    set k : ℕ := absNorm I.1
    have h_pos : 0 < k := absNorm_pos_of_nonZeroDivisors I
    have h_le : k ≤ B := by
      rify [hB]
      exact hI.trans (minkowski_bound_le_two_pow_mul_discr F)
    obtain ⟨α, hα⟩ : ∃ α : 𝓞 F, span {(k : 𝓞 F)} ⊔ span {α} = I.1 :=
      IsDedekindDomain.exists_sup_span_eq I.1.span_singleton_absNorm_le (by simpa using h_pos.ne')
    -- a lift of `α mod k` generates, together with `k`, the same ideal as `α` and `k`
    have h_lift : span {(k : 𝓞 F)} ⊔ span {(Ideal.Quotient.mk (span {(k : 𝓞 F)}) α).out} = I.1 := by
      simp [← hα, ← comap_map_quotientMk, map_span]
    exact ⟨⟨⟨k, h_pos, h_le⟩, Ideal.Quotient.mk _ α⟩, by simp [cls, h_lift]⟩
  calc classNumber F = Nat.card (ClassGroup (𝓞 F)) := card_eq_fintype_card.symm
    _ ≤ Nat.card (Σ k : Ioc 0 B, 𝓞 F ⧸ span {(k : 𝓞 F)}) := card_le_card_of_surjective cls h_surj
    _ = ∑ k : Ioc 0 B, (k : ℕ) ^ n := by
      simp only [card_sigma, ← Submodule.cardQuot_apply, ← absNorm_apply, absNorm_span_natCast,
        RingOfIntegers.rank, n]
    _ ≤ ∑ k : Ioc 0 B, B ^ n := Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left k.2.2 n
    _ = B ^ (n + 1) := by simp [_root_.pow_succ']

end ClassNumberBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, by a bijection between the
  stable subspaces of the block maps and triples (pair of stable subspaces, map, shear).
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation. It follows
  from Mackey's formula `New.Hall.blockAverage_mul` and the degree-zero case
  `New.Hall.rankInner_mul_of_isCuspidal`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

noncomputable section

namespace New

/-!
## Similarity classes of matrices and the induction product

* `New.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `New.simClassOf g` is the class of an endomorphism `g`, and `New.SimClass.dim` and
  `New.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`New.SimClass.dim_mk`).
-/

/-!
## The commutative ring of class functions and invertibility of the constant function

* `New.simClassOf_eq_dualMap`: an endomorphism is similar to its transpose; this gives
  commutativity.
-/

section HallAlgebra

open _root_.Module _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.LinearEquiv _root_.Polynomial _root_.BilinForm _root_.LinearMap.BilinForm _root_.Module.AEval' _root_.Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

/-! ### Similarity classes and stable subspaces -/

/-! ### Values of sums and products -/

/-- The block triangular endomorphism `(w, v) ↦ (b w, x w + a v)` of `V' × V`. -/
abbrev blockTriangularEnd (a : End k V) (b : End k V') (x : V' →ₗ[k] V) : V' × V →ₗ[k] V' × V :=
  (b.prod x).coprod (LinearMap.prod 0 a)

/-! ### The constant function 1 is a unit -/

end

end HallAlgebra

end New

namespace New.Hall

/-!
## Block averages, cuspidality and inner products

* `New.Hall.rankInner`, `New.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `New.Hall.brauerLift`, `New.Hall.mulMoebius`, `New.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `New.Hall.moebius` is the
  inverse of `New.Hall.constOne`.
-/

section CoproductDefs

open _root_.Module _root_.ComplexConjugate _root_.Ring

variable {k : Type*} [Field k] [Finite k] (n : ℕ) (F H : Hall k)

/-- For F on similarity classes, the function of two classes a, b averaging F over block upper
triangular endomorphisms with diagonal blocks a, b and arbitrary off-diagonal block. -/
def blockAverage : SimClass k → Hall k :=
  fun a b ↦ finMean fun x ↦ F (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))

/-- F is cuspidal: its average over block triangular endomorphisms with diagonal blocks a, b
vanishes whenever both a and b have nonzero dimension. -/
def IsCuspidal : Prop := ∀ a b : SimClass k, a.dim ≠ 0 → b.dim ≠ 0 → F.blockAverage a b = 0

/-- For n and complex functions F, H on similarity classes, the average over GL_n(k) of the
conjugate of F times H. -/
def rankInner : ℂ :=
  finMean fun g : (End k (Fin n → k))ˣ ↦ conj (F (simClassOf g.1)) * H (simClassOf g.1)

/-- The function sending a class a to the average over b in GL_n(k) of conj F(b) times the block
average `New.Hall.blockAverage` of H at (a, b). -/
def skew : Hall k := fun a ↦ rankInner n F (H.blockAverage a)

end CoproductDefs

/-! ## Mackey's formula for block averages -/

/-!
## Block averages as adjoint of the induction product

* `New.Hall.rankInner_eq_classInner_simClassOf`, `New.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

/-!
## Adjoint of multiplication by a class function

* `New.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d f c` is the scalar
  `New.Hall.rankInner d f c` times the unit.
-/

end New.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.CuspidalFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products

Let `k` be a finite field. `New.Hall k` is the ring of functions on the similarity classes
`New.SimClass k` of endomorphisms over `k`, with the parabolic induction product. In it,
𝟙 = `New.Hall.constOne` is the constant function 1, μ = `New.Hall.moebius` is its inverse, and
C_η = `New.Hall.greenCuspidal k η`. The file proves that C_η is cuspidal and that cuspidal functions
vanish off classes whose characteristic polynomial is a power of an irreducible polynomial. It
computes μ and C_η at multiplication by a field generator, and writes the inner product of C_η with
B·μ as a mean over the units of a field extension.

## Main definitions and results

* `New.Hall.crapo_complementation`, `New.Hall.isSemisimple_of_moebius_ne_zero`: μ is a Möbius
  function on the lattice of stable subspaces, so it vanishes off semisimple classes.
* `New.Hall.greenCuspidal_mul_constOne`, `New.Hall.isCuspidal_greenCuspidal`: C_η ∗ 𝟙 = −β_η, and
  C_η is cuspidal.
* `New.Hall.IsCuspidal.exists_charpoly_eq_pow`: a cuspidal function vanishes at the class of `g`
  unless the characteristic polynomial of `g` is a power of an irreducible one.
* `New.greenCuspidal_simClassOf_eq_mul`: the value of `New.Hall.greenCuspidal k η` at the class of
  `g` depends on `η` only at the elements whose Frobenius orbit gives all eigenvalues of `g`.
* `New.rankInner_greenCuspidal_mulMoebius`: the inner product on GL_{[L:k]}(k) of C_η
  (`New.Hall.greenCuspidal`) with B·μ (`New.Hall.mulMoebius`) is the mean over z ∈ L^× of conj η(φz)
  times B at multiplication by z.

Notions from other files:
* `New.Hall.IsCuspidal`: F is cuspidal when its average over block triangular endomorphisms with
  diagonal blocks a, b vanishes whenever both a and b have nonzero dimension.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ of 𝟙, multiplied in the induction product by the constant
  function 𝟙.

## Relation to the literature

Known result: Brauer lift is a virtual character; cuspidal times Steinberg is induced from a torus.
Brauer induction is not used here. The character induced from the Coxeter torus is instead divided
by the Steinberg character, read as a Möbius function on semisimple classes compatibly with the
Galois action, and only the vanishing half of Crapo's theorem is used. Source: Green 1955, Thm 1; T.
A. Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; R. Carter, Finite groups of Lie type (1985), for
Steinberg times a torus character; P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem, for the vanishing of the Möbius number off semisimple modules.

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-! ## Crapo's lemma, the inverse μ of 𝟙, and cuspidality of C_η -/

namespace New

/-!
## Supports of cuspidal class functions

Idea: the Fitting decomposition for an irreducible factor of the characteristic polynomial makes all
block triangular maps with the two given diagonal blocks similar.
-/

/-!
## Values of μ and C_η at multiplication by a field generator

Let z generate a finite extension F = k[z] of k; class functions are evaluated at multiplication by
z.
-/

/-!
## The inner product of C_η with B·μ

Let L be a finite extension of the finite field k, and let φ be a k-embedding of L into a field K.
Let η be a function K → ℂ.
-/

section CuspidalInnerProduct

open _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.Module _root_.LinearMap _root_.minpoly _root_.IntermediateField _root_.LinearMap.GeneralLinearGroup _root_.IsGalois _root_.LinearEquiv _root_.FiniteField _root_.ComplexConjugate _root_.Fintype _root_.minpoly.Fintype _root_.Module.IsTorsionBySet

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

/-- The characteristic of a finite field is prime. -/
instance instFactPrimeRingChar_solutions : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

end CuspidalInnerProduct

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.GRHReadable.New.Hall _root_.Real _root_.Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

/-- The field K is algebraically closed and the multiplicative character T : K → ℂ is injective,
so it embeds K^× in ℂ^×. -/
class IsFaithfulMulChar (K : Type*) [Field K] (T : outParam (MulChar K ℂ)) :
    Prop extends IsAlgClosed K where
  /-- The character T is injective. -/
  injective : Injective T

variable {k}

/-- Let `T` be a multiplicative character `K → ℂ`. Suppose `2 ≤ Q` and `x` is a `(Q - 1)`-th root of
unity. Then `T x = exp (2πi / (Q - 1)) ^ thetaExponent T Q x`, where `thetaExponent T Q x` is a
chosen natural number `j` with `T x = exp (2πi / (Q - 1)) ^ j` (arbitrary if none exists). So such
an exponent exists. -/
theorem apply_eq_exp_pow_thetaExponent {Q : ℕ} {x : K} (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) :
    T x = Complex.exp (2 * π * Complex.I / (Q - 1 : ℕ)) ^ thetaExponent T Q x := by
  -- `T x` is a `(Q - 1)`-th root of unity in `ℂ`, so a power of the primitive one.
  have hQ_sub_ne : NeZero (Q - 1) := ⟨Nat.sub_ne_zero_of_lt hQ⟩
  have h_root : T x ^ (Q - 1) = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨j, -, hj⟩ :=
    (Complex.isPrimitiveRoot_exp (Q - 1) (NeZero.ne _)).eq_pow_of_pow_eq_one h_root
  exact Classical.epsilon_spec (p := fun j : ℕ ↦ T x = _ ^ j) ⟨j, hj.symm⟩

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetRootChoice
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Root choices in a coset, induction, and extension of invariant characters

This file treats descent of class functions along a coset, as in Shintani descent. Given
`π : E →* Γ`, `σ ∈ Γ` and `j : G → E`, it defines root choices over `σ`. It defines the induction
`New.induceClassFn` of class functions and proves Frobenius reciprocity for it. It proves that
descent keeps inner products and commutes with induction. It also proves the following for a
`Γ`-invariant irreducible character `Y` of `G` and a virtual character `Φ` of `G ⋊ Γ` with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m for some m ∈ ℤ. Under these conditions, the
function equal to `Y` on `G` and to `Φ` off `G` is an irreducible character of `G ⋊ Γ`
(`New.IsIrreducibleChar.extend_semidirect`). Here `New.classInner` is the mean of `conj f * h`,
and `New.virtualChars` is the span of the characters.

## Main definitions and results

* `New.DescendsOnCoset`: the function `h` on `E` descends to `f` on `G` over the coset of `σ`:
  `h s = f γ` for every `s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`.
* `New.IsRootChoice`, `New.exists_isRootChoice`: a conjugation-equivariant choice, for each `γ`, of
  a root `r γ` over `σ` with `r γ ^ orderOf σ = j γ`, and its existence for the units of an algebra
  over a finite field with a semilinear Galois action.
* `New.IsRootChoice.exists_conj_eq_of_map_eq`, `New.IsRootChoice.index_mul_finMean_eq_classInner`:
  the roots meet every class over `σ`, and descent keeps inner products.
* `New.IsRootChoice.descendsOnCoset_comp`: a function `g` invariant under the kernel of `π` descends
  to `g ∘ r`.
* `New.classInner_induceClassFn_of_surjective`: Frobenius reciprocity for `New.induceClassFn` when
  `π ∘ ρ` is onto.
* `New.DescendsOnCoset.induce`: descent commutes with induction.

Notions from other files:
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`, `f 1
  * New.classInner f (h (· * y)) = New.classInner f h * f y`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

section CosetRoots

open _root_.GRHReadable.Finset _root_.Finset _root_.Function _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ComplexConjugate _root_.SemidirectProduct _root_.AddMonoidAlgebra _root_.ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

open scoped _root_.Classical in
/-- The number of x in the kernel of π with xtx⁻¹ = s, as a complex number. -/
noncomputable def conjCount (s t : E) : ℂ :=
  ∑ x : E, if π x = 1 ∧ x * t * x⁻¹ = s then (1 : ℂ) else 0

/-- Induction of f along ρ over Γ: at s, the index of ker(π∘ρ) times the mean over t ∈ E' of
f(t)·#{x ∈ ker π : xρ(t)x⁻¹ = s}. -/
noncomputable def induceClassFn (ρ : E' →* E) (f : E' → ℂ) (s : E) : ℂ :=
  (π.comp ρ).ker.index * classInner (conjCount π s ∘ ρ) f

/-! ### Induction of class functions -/

/-! ### Semidirect products: existence of roots, extension of characters -/

end CosetRoots

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.IsogenyFlatness
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsAbelianSchemeObjOverSchemePullback _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.tangentCoords_zero _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isogenies: factorisation of homomorphisms, finiteness and flatness

Two facts on isogenies. Over an Artinian ring, a homomorphism that kills the kernel of an isogeny
factors through it. Over a local ring, a quasi-finite surjective homomorphism of abelian schemes is
an isogeny.

* `New.Variety.exists_isAdditive_comp_eq_of_isIsogeny`: over an Artinian ring, a homomorphism that
  kills the kernel of an isogeny `f`, tested on finite local algebras, factors through `f`.
* `New.Variety.isIsogeny_of_locallyQuasiFinite`: over a local ring, a locally quasi-finite
  surjective homomorphism of abelian schemes is finite and flat.

Notions from other files:
* `New.specOver`: The spectrum of an R-algebra B, as a scheme over Spec R.
* `New.IsAbelianScheme`: A commutative group scheme that is smooth and proper over the base, and on
  which multiplication by every m ≠ 0 is surjective.
* `New.IsIsogeny`: A homomorphism that is finite, flat and surjective.

## Relation to the literature

Known result: Factorisation through an isogeny, and quasi-finite surjective homomorphisms of abelian
schemes are finite flat. Here an abelian scheme means a smooth and proper commutative group scheme
on which multiplication by every m ≠ 0 is surjective; the base is an Artinian ring for the first
result and a local ring for the second. Source: B. Edixhoven, G. van der Geer, B. Moonen, Abelian
Varieties (draft), ch. IV §3; The Stacks project, Section 0BF9; EGA IV and S. Bosch, W.
Lütkebohmert, M. Raynaud, Néron Models (1990) 7.3, 8.1.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Category _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.AlgebraicGeometry.HasRingHomProperty _root_.CategoryTheory.MorphismProperty _root_.RingHom _root_.Algebra.RingHom _root_.Module _root_.AlgebraicGeometry.Flat _root_.RingHom.Flat _root_.Module.Flat _root_.LinearMap _root_.IsLocalRing _root_.Module.IsLocalRing _root_.CategoryTheory.Over _root_.CategoryTheory.MorphismProperty.Over _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.IsLocalization _root_.IsLocalization.AtPrime _root_.CategoryTheory.AddMonObj

namespace New.Variety

/-- Let `A` be a commutative group scheme and `B`, `C` abelian schemes over an Artinian ring `k`.
Let `f : A ⟶ B` be an isogeny and `g : A ⟶ C` a homomorphism that kills every point of the
kernel of `f` with values in a finite local Noetherian `k`-algebra `S`. Then `g` factors through `f`
by a homomorphism. -/
lemma exists_isAdditive_comp_eq_of_isIsogeny {k : Type} [CommRing k] [IsArtinianRing k]
    {A B C : Over (Spec (of k))} [AddObj A] [IsAbelianScheme B] [IsAbelianScheme C] (f : A ⟶ B)
    [f_isog : IsIsogeny f] (g : A ⟶ C) [IsAdditive g]
    (h_loc : ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k S] [Module.Finite k S]
      [IsNoetherianRing S] (y : specOver k S ⟶ A), y ≫ f = 0 → y ≫ g = 0) :
    ∃ j : B ⟶ C, IsAdditive j ∧ f ≫ j = g := by
  -- The kernel of `f`: a closed subscheme `ι : Spec S ⟶ A` with `S` finite over `k`.
  obtain ⟨S, ι, S_fin, -, ι_closed, ι_ker, ι_lift⟩ :=
    exists_finite_kernel_ring (f := f) inferInstance
  -- `g` kills the kernel: the ideal `I` cutting out `ι ≫ g = 0` is zero in each
  -- localisation at a maximal ideal.
  have g_ker : ι ≫ g = 0 := by
    obtain ⟨I, -, hI⟩ := exists_ideal_le_ker_iff_factors ζ[C].left (ι ≫ g).left
    have I_zero : I ≤ RingHom.ker (RingHom.id S) := by
      refine fun s hs ↦ eq_zero_of_localization s fun J _ ↦ ?_
      -- Over the Artinian ring `k` the localisation `S_J` is again finite, so `h_loc` applies.
      have J_fin : Module.Finite k (Localization.AtPrime J) := .of_quasiFinite
      have J_noeth : IsNoetherianRing (Localization.AtPrime J) := EssFiniteType.isNoetherianRing k _
      let y : specOver k (Localization.AtPrime J) ⟶ A :=
        specOver.map ⟨algebraMap S _, fun _ ↦ rfl⟩ ≫ ι
      exact (hI _).mpr
        (eq_zero_iff_factors_zero_section.mp (h_loc _ y (by simp [y, ι_ker]))) hs
    simpa [eq_zero_iff_factors_zero_section] using (hI (.id S)).mp I_zero
  have g_zero {T : Over (Spec (of k))} (a : T ⟶ A) (ha : a ≫ f = 0) : a ≫ g = 0 := by
    obtain ⟨z, rfl⟩ := ι_lift a ha
    simp [g_ker]
  -- Descend `g` along the fpqc cover `f`; the relation, the graph `a ≫ f = b`, is stable.
  have h_nat {T' T : Over (Spec (of k))} {a : T ⟶ A} {b : T ⟶ B} (t : T' ⟶ T) (h_ab : a ≫ f = b) :
      (t ≫ a) ≫ f = t ≫ b := by rw [assoc, h_ab]
  have h_sub {T : Over (Spec (of k))} {a a' : T ⟶ A} {b b' : T ⟶ B} (h_ab : a ≫ f = b)
      (h_ab' : a' ≫ f = b') : (a - a') ≫ f = b - b' := by rw [AddGrpObj.sub_comp, h_ab, h_ab']
  have h_cover : Presieve.singleton f.left ∈ Scheme.fpqcPrecoverage B.left := by simp
  obtain ⟨j, j_add, hj⟩ := exists_hom_of_rel g (fun a b ↦ a ≫ f = b) h_nat h_sub g_zero
    (.singleton f.left) h_cover fun Z a h_mem ↦ by cases h_mem; exact ⟨homMk (𝟙 _), rfl⟩
  -- Applied to the point `𝟙 A`, related to `f`, the factorisation gives `f ≫ j = g`.
  exact ⟨j, j_add, (hj A (𝟙 A) f (id_comp f)).trans (id_comp g)⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Pairings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.tangentCoords_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pairings of line bundle classes on abelian schemes and their fpqc descent

This file studies classes of line bundles on commutative group schemes and abelian schemes. Line
bundles are cocycles (`New.LineBundle`), and `New.Pic` is written additively. For a class `c` and
points `x`, `y`, the pairing `New.Pic.pairing c x y` is the class (x + y)^*c − x^*c − y^*c + 0^*c.
The file proves rules for the pairing, a quasi-finiteness criterion, and stability of abelian
schemes under base change. It also treats the descent of identities between pairings along an fpqc
cover.

## Main definitions and results

* `New.Variety.locallyQuasiFinite_of_pull_picClass`: a map that pulls a class back to a nonzero
  multiple of an embedding class is locally quasi-finite.
* `New.Pic.ParallelogramLaw.pairing_nsmul_left`, `New.Variety.pairing_comm`,
  `New.Variety.pairing_comp`: rules for the pairing.
* `New.Variety.pull_nsmul_eq_sq_smul`: over a local ring, multiplication by `m` pulls `c` back to
  `m² c` if `c` satisfies the parallelogram law.

Notions from other files:
* `New.Pic.atPoint`: For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T.
* `New.Pic.ParallelogramLaw`: (x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c) for all points.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.IsProjEmbedding L s`: `L` embeds `X` in projective space over `S`: it is a linear
  system, `s` is proper, and points of one chart with the same coordinates and the same image in `S`
  are equal.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Quasi-finiteness, rules for the pairing, and multiplication by m -/

/-!
## Descent of pairing identities along an fpqc cover

A' is a base change to S of an abelian variety over a field, and f : A → A₁ is flat, surjective and
quasi-compact over S.

* `New.Variety.eq_pull_zero_section`: a class on A₁ × A' that is trivial on A × A' is pulled back
  from A₁ × 0.
* `New.Variety.pairing_eq_of_fpqc_cover`: an identity between two pairings that holds for points
  factoring through f holds for all points.

The idea: global functions on a base change of A' are constant along A'
(`New.Variety.hasConstFunctions_of_isPullback`), so a frame normalised along the zero section
descends.
-/

section PairingDescent

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Over _root_.GRHReadable.New _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Pic

/-- Let `f : A → A₁` be a morphism over `S`. For `T`-points `x` of `A` and `a` of `A'`, the point
`(x, a)` of `A × A'` maps to `(f x, a)` under `f × 1` (as morphisms of underlying schemes). -/
lemma New.Variety.lift_left_comp_whiskerRight_left {S : Scheme.{0}} {A A₁ T A' : Over S}
    (x : T ⟶ A) (a : T ⟶ A') (f : A ⟶ A₁) :
    (lift x a).left ≫ (f ▷ A').left = (lift (x ≫ f) a).left := by
  rw [← comp_left, lift_whiskerRight]

/-- Let `f : A → A₁` be a morphism over `S`. Two `Y`-points of `A × A'` with the same image under
`f × 1` lie over one point `s` of `S` and have the form `(x, z)` and `(y, z)` with `f x = f y`. -/
lemma New.Variety.exists_eq_lift_of_comp_whiskerRight_eq {S : Scheme.{0}} {A A₁ A' : Over S}
    (f : A ⟶ A₁) {Y : Scheme}
    {t t' : Y ⟶ (A ⊗ A').left} (same_image : t ≫ (f ▷ A').left = t' ≫ (f ▷ A').left) :
    ∃ (s : Y ⟶ S) (x y : Over.mk s ⟶ A) (z : Over.mk s ⟶ A'),
      x ≫ f = y ≫ f ∧ (lift x z).left = t ∧ (lift y z).left = t' := by
  let s : Y ⟶ S := t ≫ (A ⊗ A').hom
  have ht' : t' ≫ (A ⊗ A').hom = s := by
    rw [← Over.w (f ▷ A'), ← reassoc_of% same_image, Over.w]
  -- `t` and `t'` underlie points `u` and `u'` over `s`; take their components
  obtain ⟨u, hu⟩ : ∃ u : Over.mk s ⟶ A ⊗ A', u.left = t := ⟨homMk t, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Over.mk s ⟶ A ⊗ A', u'.left = t' := ⟨homMk t' ht', rfl⟩
  have h_image : u ≫ f ▷ A' = u' ≫ f ▷ A' := by
    apply OverMorphism.ext
    rw [comp_left, comp_left, hu, hu', same_image]
  have h_fst : (u ≫ fst A A') ≫ f = (u' ≫ fst A A') ≫ f := by simpa using h_image =≫ fst A₁ A'
  have h_snd : u ≫ snd A A' = u' ≫ snd A A' := by simpa using h_image =≫ snd A₁ A'
  refine ⟨s, u ≫ fst A A', u' ≫ fst A A', u ≫ snd A A', h_fst, ?_, ?_⟩
  · rw [lift_comp_fst_snd, hu]
  · rw [h_snd, lift_comp_fst_snd, hu']

variable {k : Type} [Field k]
  {A₀ : Over (Spec ⟨k⟩)} [IsAbelianScheme A₀] [IsIntegral A₀.left] {S : Scheme}
  {A A₁ A' B B' : Over S} [AddObj A'] [AddObj B] [AddObj B']
  {p : A'.left ⟶ A₀.left} {q : S ⟶ Spec (CommRingCat.of k)}

/-- Let A' be the base change of an integral abelian variety over a field (`hp`), and let `u` be a
frame of the pull-back of `L` along `f × 1`. For points `x`, `y` of `A` with `f x = f y`, the
values of `u` at `(x, a)` and `(y, a)` differ by a factor that does not depend on `a`. -/
lemma New.Variety.exists_apply_lift_eq_mul_of_isFrame (hp : IsPullback p A'.hom A₀.hom q)
    {f : A ⟶ A₁} {ι : Type} {L : LineBundle (A₁ ⊗ A').left ι} {u : ι → PointFn (A ⊗ A').left}
    (hu : (L.pull (f ▷ A').left).IsFrame u) {R : CommRingCat} {s : Spec R ⟶ S} {x y : Over.mk s ⟶ A}
    (hxy : x ≫ f = y ≫ f) :
    ∃ r : R, ∀ (j : ι) (a : Over.mk s ⟶ A'), LandsIn (lift (y ≫ f) a).left (L.opens j) →
      u j R (lift x a).left = r * u j R (lift y a).left := by
  -- The frames pulled back along `x × 1` and `y × 1` differ by a global function `r` on the base
  -- change of `A'` along `s`, and such a function is constant along `A'`.
  have frame (w : Over.mk s ⟶ A) (hw : w ≫ f = y ≫ f) :
      (L.pull ((y ≫ f) ▷ A').left).IsFrame fun j : ι ↦ (u j).pull (w ▷ A').left := by
    rw [← hw, comp_whiskerRight]
    exact hu.pull (w ▷ A').left
  obtain ⟨h_section_x, -⟩ := frame x hxy
  obtain ⟨r, hr⟩ := (frame y rfl).exists_eq_mul h_section_x
  have const : HasConstFunctions (X := (Over.mk s ⊗ A').left) (Limits.pullback.fst s A'.hom) :=
    hasConstFunctions_of_isPullback (.paste_horiz (.flip (.of_hasPullback ..)) hp)
  have h_over (a : Over.mk s ⟶ A') :
      (lift (𝟙 (Over.mk s)) a).left ≫ (fst (Over.mk s) A').left = 𝟙 (Over.mk s).left := by
    rw [← comp_left, lift_fst, id_left]
  refine ⟨PointFn.ofSection r R (lift (𝟙 (Over.mk s)) 0).left, fun j a ha ↦ ?_⟩
  have h_point {X : Over S} (w : Over.mk s ⟶ X) :
      (lift (𝟙 (Over.mk s)) a).left ≫ (w ▷ A').left = (lift w a).left := by
    rw [lift_left_comp_whiskerRight_left, Category.id_comp]
  have h_value : u j R ((lift (𝟙 (Over.mk s)) a).left ≫ (x ▷ A').left) =
      PointFn.ofSection r R (lift (𝟙 (Over.mk s)) a).left *
        u j R ((lift (𝟙 (Over.mk s)) a).left ≫ (y ▷ A').left) := by
    rw [← h_point (y ≫ f)] at ha
    exact hr j R (lift (𝟙 (Over.mk s)) a).left ha
  rw [h_point x, h_point y] at h_value
  rw [h_value, const r R _ _ ((h_over a).trans (h_over 0).symm)]

/-- Let A' be the base change along q : S → Spec k of an integral abelian variety A₀ over a field k
(`hp`), and let f : A → A₁ be flat, surjective and quasi-compact over S. A class in Pic(A₁ × A')
that is trivial on A × A' equals its pull-back along (x, a) ↦ (x, 0). -/
lemma New.Variety.eq_pull_zero_section (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (c : Pic (A₁ ⊗ A').left) (hc : Pic.pull (f ▷ A').left c = 0) :
    c = Pic.pull (A₁ ◁ 0).left c := by
  -- Let `L` represent `c`, and `u` be a frame of the pullback of `L` to `A ⊗ A'`; divide it by its
  -- value along the zero section. The quotient descends to `A₁ ⊗ A'`, because two lifts of a point
  -- change `u` by a global function on a base change of `A'`, which is constant along `A'` and
  -- cancels.
  obtain ⟨ι, L⟩ := c
  obtain ⟨u, hu⟩ : ∃ u : ι → PointFn (A ⊗ A').left, (L.pull (f ▷ A').left).IsFrame u :=
    exists_isFrame_of_picClass_eq_zero hc
  have zero_frame : ((L.pull (A₁ ◁ (0 : A' ⟶ A')).left).pull (f ▷ A').left).IsFrame
      fun j : ι ↦ (u j).pull (A ◁ (0 : A' ⟶ A')).left := by
    rw [← LineBundle.pull_comp, ← comp_left, ← whisker_exchange f 0, comp_left,
      LineBundle.pull_comp]
    exact hu.pull _
  -- `u (x, z) / u (x, 0)` is a frame of the pullback of `L ⊗ ((A₁ ◁ 0)^* L)⁻¹`
  have normalised := hu.mul zero_frame.inv
  have h_flat : Flat (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  have h_surj : Surjective (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  have h_qc : QuasiCompact (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  -- by fpqc descent it suffices that its values at `t`, `t'` agree when their images agree
  refine picClass_eq_iff.mpr (exists_isFrame_of_fpqc _ normalised fun i R t t' same_image hi ↦ ?_)
  -- write `t = (x, z)` and `t' = (y, z)` as points over `s` with `x ≫ f = y ≫ f`
  obtain ⟨s, x, y, z, hxy, rfl, rfl⟩ := exists_eq_lift_of_comp_whiskerRight_eq f same_image
  obtain ⟨r, ratio⟩ := exists_apply_lift_eq_mul_of_isFrame hp hu hxy
  have h_zero {X : Over S} (w : Over.mk s ⟶ X) :
      (lift w z).left ≫ (X ◁ (0 : A' ⟶ A')).left = (lift w 0).left := by
    rw [← comp_left, lift_whiskerLeft, comp_zero]
  have h_image : (lift x z).left ≫ (f ▷ A').left = (lift (y ≫ f) z).left := by
    rw [lift_left_comp_whiskerRight_left, hxy]
  obtain ⟨h₁, h₂⟩ : LandsIn ((lift x z).left ≫ (f ▷ A').left) (L.opens i.1) ∧
      LandsIn (((lift x z).left ≫ (f ▷ A').left) ≫ (A₁ ◁ (0 : A' ⟶ A')).left) (L.opens i.2) :=
    landsIn_inf.1 hi
  obtain ⟨-, u_unit⟩ := hu
  have h_unit : IsUnit (u i.1 R (lift x z).left) := u_unit i.1 R (lift x z).left h₁
  rw [h_image] at h₁
  rw [h_image, h_zero] at h₂
  -- the factor `r` is a unit, so it cancels between `a = z` and `a = 0`
  have hr_unit : IsUnit r := by
    rw [ratio i.1 z h₁] at h_unit
    exact isUnit_of_mul_isUnit_left h_unit
  change u i.1 R (lift x z).left * Ring.inverse (u i.2 R ((lift x z).left ≫ (A ◁ 0).left)) =
    u i.1 R (lift y z).left * Ring.inverse (u i.2 R ((lift y z).left ≫ (A ◁ 0).left))
  rw [h_zero, h_zero, ratio i.1 z h₁, ratio i.2 0 h₂, Ring.mul_inverse_rev]
  linear_combination (u i.1 R (lift y z).left * Ring.inverse (u i.2 R (lift y 0).left)) *
    Ring.mul_inverse_cancel r hr_unit

/-- Let A' be the base change of an integral abelian variety over a field (`hp`), let f : A → A₁ be
flat, surjective and quasi-compact, let a, a' be morphisms from A₁, and let b, b' be homomorphisms
on A'. If ⟨a(x), b(y)⟩_c = ⟨a'(x), b'(y)⟩_c' for all points x of A₁
factoring through f and y of A', it holds for all x. -/
lemma New.Variety.pairing_eq_of_fpqc_cover (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] {c : Pic B.left} {c' : Pic B'.left}
    (a : A₁ ⟶ B) (b : A' ⟶ B) [IsAdditive b] (a' : A₁ ⟶ B') (b' : A' ⟶ B') [IsAdditive b']
    (h_cover : ∀ ⦃T : Over S⦄ (x : T ⟶ A) (y : T ⟶ A'),
      Pic.pairing c (x ≫ f ≫ a) (y ≫ b) = Pic.pairing c' (x ≫ f ≫ a') (y ≫ b'))
    ⦃T : Over S⦄ (x : T ⟶ A₁) (y : T ⟶ A') :
    c.pairing (x ≫ a) (y ≫ b) = c'.pairing (x ≫ a') (y ≫ b') := by
  -- the difference `d` of the two pairings at the universal point is trivial on `A ⊗ A'`
  let d : Pic (A₁ ⊗ A').left :=
    c.pairing (fst A₁ A' ≫ a) (snd A₁ A' ≫ b) - c'.pairing (fst A₁ A' ≫ a') (snd A₁ A' ≫ b')
  have trivial_on_cover : Pic.pull (f ▷ A').left d = 0 := by
    simp_all [d, Pic.pairing, Pic.atPoint, ← Pic.pull_comp, ← comp_left, -lift_left, comp_add]
  -- so its value at `(x, y)` is its value at `(x, 0)`, where both pairings vanish
  have h_zero_section : d = Pic.pull (A₁ ◁ 0).left d := eq_pull_zero_section hp f d trivial_on_cover
  simpa [d, Pic.pairing, Pic.atPoint, ← Pic.pull_comp, ← comp_left, sub_eq_zero, -lift_left,
    comp_add] using congrArg (Pic.pull (lift x y).left) h_zero_section

end PairingDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.TangentCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Étale coordinates at zero, infinitesimal points and unramified torsion

Let A be a commutative group scheme over S with an action of a ring O. The file studies the tangent
space of A at 0 through coordinate functions evaluated at points that vanish modulo a square-zero
ideal.

## Main definitions and results

* `New.IsSqZeroExt`, `New.IsInfinitesimal`, `New.tangentCoords`: square-zero extensions ψ, points
  that vanish modulo ker ψ, and their coordinates z(y) − z(0).
* `New.IsEtaleChart`, `New.exists_isEtaleChart`: étale coordinates; they exist on a smooth scheme.
* `New.IsLieChart`, `New.exists_isLieChart`: coordinates at 0 that are additive on infinitesimal
  points and in which O acts by matrices.
* `New.HasSignature`, `New.HasSignature.of_points`: the rank-one signature condition for ρ, b, b' on
  these matrices passes from a jointly injective family of ring maps to every map φ into a local
  ring for which φ(ρ b − ρ b') is a unit.
* `New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero`: torsion of invertible order in an abelian
  scheme over a local ring is unramified. The ideal I cutting out the locus where the section
  vanishes satisfies I ≤ I² by
  `New.IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero`, so I = 0 by Nakayama's
  lemma.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

noncomputable section

/-!
## Étale coordinates at 0, the Lie action and infinitesimal points

The tangent space at 0 of a commutative group scheme A over S, through coordinates. The coordinate
functions are sections over an open V. They are evaluated at ring-valued points through
`New.PointFn.ofSection`. `New.LandsIn t V` says that the point t lands in the open V, `AddObj A`
makes A a commutative group scheme over S (group structures on all Hom(T, A), functorial in T), and
`New.ModuleObj O A` is an action of the ring O on A (O-module structures on all groups Hom(T, A),
functorial in T).
-/

section TangentCoords

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.CommRingCat _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

variable {S X : Scheme} {A : Over S} {ι O : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  {f : X ⟶ S} [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} {ψ : C ⟶ C'} {z : ι → Γ(A.1, V)}
  {y : Over.mk t ⟶ A} [CommRing O] [ModuleObj O A]

/-! ### Existence of charts; the signature condition -/

/-- The two conditions of `New.IsSqZeroExt` as one conjunction. -/
lemma IsSqZeroExt.surjective_and_mul_eq_zero (hψ : IsSqZeroExt ψ) :
    (⇑ψ).Surjective ∧ ∀ a b : C, ψ a = 0 → ψ b = 0 → a * b = 0 :=
  ⟨hψ.coe_surjective, fun _ _ ↦ hψ.mul_eq_zero⟩

/-- The kernel of a square-zero extension ψ is a nilpotent ideal: its square is zero. -/
lemma IsSqZeroExt.isNilpotent_ker (hψ : IsSqZeroExt ψ) : IsNilpotent (RingHom.ker ψ.hom) := by
  refine ⟨2, ?_⟩
  simp_all [hψ.surjective_and_mul_eq_zero, ← le_bot_iff, Ideal.mul_le, sq]

/-- For a square-zero extension ψ : C → C', the map Spec C' → Spec C is surjective. -/
lemma IsSqZeroExt.surjective_specMap (hψ : IsSqZeroExt ψ) : Surjective (Spec.map ψ) := by
  -- A surjection with nil kernel induces a homeomorphism of spectra.
  have h_pow_mem (x : C') : ∃ n > 0, x ^ n ∈ ψ.hom.range := ⟨1, by simp [hψ.coe_surjective x]⟩
  have h_ker_le (a : C) (ha : a ∈ RingHom.ker ψ.hom) : a ∈ nilradical C :=
    ⟨2, by simp_all [hψ.surjective_and_mul_eq_zero, sq]⟩
  have h_homeo : IsHomeomorph (PrimeSpectrum.comap ψ.hom) :=
    PrimeSpectrum.isHomeomorph_comap ψ.hom h_pow_mem h_ker_le
  exact ⟨h_homeo.surjective⟩

/-- For a square-zero extension ψ : C → C', a point y : Spec C → X lands in the open V if its
restriction along Spec C' → Spec C does. -/
lemma IsSqZeroExt.landsIn_of_comp (hψ : IsSqZeroExt ψ) {y : Spec C ⟶ X} {V : X.Opens}
    (h_in : LandsIn (Spec.map ψ ≫ y) V) : LandsIn y V :=
  -- Every point of Spec C is the image of a point of Spec C', where the composite lands in V.
  hψ.surjective_specMap.surj.forall.mpr h_in

open _root_.MvPolynomial _root_.Algebra _root_.CategoryTheory.Algebra _root_.Algebra.FormallySmooth _root_.AlgebraicGeometry.FormallyUnramified _root_.Algebra.FormallyUnramified _root_.RingHom _root_.Algebra.RingHom in
/-- If f : X → S is smooth of relative dimension d, every point x of X has an open neighbourhood
V on which some d functions are étale coordinates for f. -/
lemma exists_isEtaleChart (x : X) {d : ℕ} (hf : SmoothOfRelativeDimension d f) :
    ∃ V : X.Opens, ∃ z : Fin d → Γ(X, V), x ∈ V ∧ IsEtaleChart f V z := by
  -- On affine opens `V` over `U` the map is étale over a polynomial ring; the images of the
  -- variables are the coordinates, and étale means unique lifting along `ψ`.
  obtain ⟨U, hU, V, hV, hx, hVU, h_smooth⟩ := hf.exists_isStandardSmoothOfRelativeDimension x
  obtain ⟨g, hg, h_etale⟩ := h_smooth.exists_etale_mvPolynomial
  refine ⟨V, g ∘ .X, hx, fun C C' ψ hψ t y l hy hyt hl ↦ ?_⟩
  -- A point `ρ` of `V` lies over `σ` and has coordinates `l` iff `ρ ∘ g` is evaluation at `(σ, l)`.
  have h_point_iff {C : CommRingCat} (ρ : Γ(X, V) ⟶ C) (σ : Γ(S, U) ⟶ C) (l : Fin d → C) :
      (map ρ ≫ hV.fromSpec) ≫ f = map σ ≫ hU.fromSpec ∧
          (PointFn.ofSection · C (map ρ ≫ hV.fromSpec)) ∘ g ∘ .X = l ↔
        ρ.hom.comp g = eval₂Hom σ.hom l := by
    -- `map_comp` is left out: it would undo the folding of `Spec.map` by `← map_comp_assoc`.
    simp [-map_comp, map_inj, hg, ← hU.SpecMap_appLE_fromSpec _ hV hVU, ← map_comp_assoc,
      cancel_mono, CommRingCat.hom_ext_iff, comp_assoc, MvPolynomial.ringHom_ext'_iff,
      _root_.funext_iff]
  -- Write `t` and `y` as ring maps `σ : Γ(S, U) ⟶ C` and `ξ : Γ(X, V) ⟶ C'`.
  obtain ⟨σ, rfl⟩ : ∃ σ : Γ(S, U) ⟶ C, map σ ≫ hU.fromSpec = t := by
    rw [← landsIn_opensRange, hU.opensRange_fromSpec]
    exact hψ.landsIn_of_comp (by simpa [← hyt] using landsIn_preimage.mp (hy.mono hVU))
  obtain ⟨ξ, rfl⟩ := landsIn_opensRange.mp (by rwa [hV.opensRange_fromSpec])
  have hξ : ξ.hom.comp g = eval₂Hom (σ ≫ ψ).hom (ψ ∘ l) :=
    (h_point_iff ξ (σ ≫ ψ) (ψ ∘ l)).1 ⟨by simp [hyt], hl.symm⟩
  algebraize [g, eval₂Hom σ.hom l, eval₂Hom (σ ≫ ψ).hom (ψ ∘ l)]
  have h_nil : IsNilpotent (ker ψ.hom) := hψ.isNilpotent_ker
  -- Existence: `g` is formally smooth, so `ξ` lifts to an algebra map `ρ` into `C`.
  obtain ⟨ρ, rfl⟩ :
      ∃ ρ : Γ(X, V) →ₐ[MvPolynomial (Fin d) Γ(S, U)] C, ofHom ρ.toRingHom ≫ ψ = ξ := by
    let ξ_alg : Γ(X, V) →ₐ[MvPolynomial (Fin d) Γ(S, U)] C' := ⟨ξ.hom, RingHom.congr_fun hξ⟩
    let ψ_alg : C →ₐ[MvPolynomial (Fin d) Γ(S, U)] C' := ⟨ψ.hom, map_eval₂Hom _ _ _⟩
    refine ⟨liftOfSurjective ξ_alg ψ_alg hψ.coe_surjective h_nil, ?_⟩
    ext a
    exact AlgHom.congr_fun (comp_liftOfSurjective ξ_alg ψ_alg hψ.coe_surjective h_nil) a
  obtain ⟨hρ_over, hρ_coord⟩ :=
    (h_point_iff (ofHom ρ.toRingHom) σ l).2 (RingHom.ext ρ.commutes)
  refine ⟨homMk _ hρ_over, ⟨by simp, hρ_coord⟩,
    fun ⟨y', _, hy'_over⟩ ⟨hy'_red, hy'_coord⟩ ↦ ?_⟩
  -- Uniqueness: another lift is an algebra map `ρ'` congruent to `ρ`, and `g` is unramified.
  obtain ⟨ρ', rfl⟩ := landsIn_opensRange.mp
    (hψ.landsIn_of_comp (landsIn_opensRange.mpr ⟨ofHom ρ.toRingHom ≫ ψ, hy'_red.symm⟩) :
      LandsIn y' hV.fromSpec.opensRange)
  have h_alg : ρ'.hom.comp g = eval₂Hom σ.hom l := (h_point_iff ρ' σ l).1 ⟨hy'_over, hy'_coord⟩
  have h_red : ρ' ≫ ψ = ofHom ρ.toRingHom ≫ ψ := by
    simpa [-map_comp, ← map_comp_assoc, cancel_mono, map_inj] using hy'_red
  obtain rfl : ⟨ρ'.hom, RingHom.congr_fun h_alg⟩ = ρ :=
    FormallyUnramified.ext' ψ.hom h_nil _ _ (ConcreteCategory.congr_hom h_red)
  rfl

/-- Let `ρ : O → B` be a ring map, `b, b'` elements of `O`, and `m(a)` square matrices over `B`
indexed by `ι`. `New.HasSignature` means that some vector `X` with a unit coordinate has
`m(a)X = ρ(a)X` for all `a`, and `m(b) − ρ(b')·1 = Xξᵀ` for some vector `ξ`. If ring maps
`σ n : B → D` with jointly trivial kernel are such that this holds after applying each `σ n`, then
it holds after applying every `φ : B → C` with `C` local and `φ(ρ(b) − ρ(b'))` a unit. -/
lemma HasSignature.of_points [Fintype ι] [DecidableEq ι]
    {ρ : O →+* B} {b b' : O} {N : Sort*} {m : O → Matrix ι ι B}
    {σ : N → (B ⟶ D)} (h_inj : ∀ r : B, (∀ n : N, σ n r = 0) → r = 0)
    (h_points : ∀ n : N, HasSignature ((σ n).hom.comp ρ) b b' fun a : O ↦ (m a).map (σ n))
    (φ : B ⟶ C) [IsLocalRing C] (h_unit : IsUnit (φ (ρ b - ρ b'))) :
    HasSignature (φ.hom.comp ρ) b b' fun a : O ↦ (m a).map φ := by
  -- Put `q = m b - ρ b'`. Three identities hold after every `σ n`, where `q = X ξᵀ` and `X` is an
  -- eigenvector, so they hold in `B`, as the `σ n` are jointly injective: the trace of `q` is
  -- `ρ b - ρ b'`, its columns are eigenvectors and its 2 × 2 minors vanish. In the local ring `C`
  -- some diagonal entry of `q` is then a unit.
  have h_points_exists : ∀ n : N, ∃ (X ξ : ι → D) (k : ι), IsUnit (X k) ∧
      (∀ a : O, (m a).map (σ n) *ᵥ X = σ n (ρ a) • X) ∧
      (m b).map (σ n) - σ n (ρ b') • 1 = vecMulVec X ξ := h_points
  choose X ξ k hX_unit hX_eigen hX_rank using h_points_exists
  obtain ⟨q, hq⟩ : ∃ q : Matrix ι ι B, q + ρ b' • 1 = m b := add_right_surjective _ _
  have h_eigen (n : N) (a : O) (i : ι) : ∑ j : ι, σ n (m a i j) * X n j = σ n (ρ a) * X n i :=
    congrFun (hX_eigen n a) i
  have h_rank (n : N) (i j : ι) : σ n (q i j) = X n i * ξ n j := by
    simpa [← hq, Matrix.map_add, map_smul', vecMulVec] using congr_fun₂ (hX_rank n) i j
  have h_eigen_b (n : N) (i : ι) :
      ∑ j : ι, σ n (q i j) * X n j + σ n (ρ b') * X n i = σ n (ρ b) * X n i := by
    simpa [← hq, one_apply, add_mul, Finset.sum_add_distrib, apply_ite (σ n)] using h_eigen n b i
  have h_trace : ρ b - ρ b' - ∑ i, q i i = 0 := by
    -- `q X = (ξ ⬝ X) X` is the trace times `X`; compare with `q X = (ρ b - ρ b') X` at a unit
    -- entry of `X`.
    refine h_inj _ fun n ↦ (hX_unit n).mul_left_eq_zero.1 ?_
    have h_comm : ∑ j : ι, σ n (q (k n) j) * X n j = ∑ j : ι, σ n (q j j) * X n (k n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h_rank n (k n) j, h_rank n j j]
      ring
    simp [sub_mul, Finset.sum_mul, ← h_eigen_b n (k n), h_comm]
  -- The columns of `q` are eigenvectors of every `m a`, and the 2 × 2 minors of `q` vanish.
  have h_col (a : O) (i l : ι) : ∑ j : ι, m a i j * q j l - ρ a * q i l = 0 :=
    h_inj _ fun n ↦ by simp [← mul_assoc, ← Finset.sum_mul, h_rank, h_eigen]
  have h_minor (i j l : ι) : q l l * q i j - q i l * q l j = 0 :=
    h_inj _ fun n ↦ by simp only [map_sub, map_mul, h_rank]; ring
  rw [sub_eq_zero.1 h_trace, map_sum] at h_unit
  obtain ⟨l, -, c, hc⟩ := exists_of_isUnit_sum h_unit
  -- The eigenvector is the `l`-th column of `q`, and `ξ` is the `l`-th row divided by `q l l`.
  refine ⟨fun i ↦ φ (q i l), fun j ↦ ↑c⁻¹ * φ (q l j), l, ⟨c, hc⟩, fun a ↦ funext fun i ↦ ?_, ?_⟩
  · simpa [mulVec, dotProduct, sub_eq_zero] using congrArg φ (h_col a i l)
  · have h_entry (i j : ι) : φ (q i j) = φ (q i l) * (↑c⁻¹ * φ (q l j)) := by
      have h_minor_φ : c * φ (q i j) = φ (q i l) * φ (q l j) := by
        rw [hc, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, h_minor i j l, map_zero]
      rw [← one_mul (φ (q i j)), ← c.inv_mul, mul_assoc, h_minor_φ]
      ring
    simpa [← hq, Matrix.map_add, map_smul', ← ext_iff, vecMulVec] using h_entry

namespace IsEtaleChart

/-! ### Points that vanish modulo a square-zero ideal -/

/-- Let z be étale coordinates on an open V of A containing the zero C-point (over
t : Spec C → S), and ψ a square-zero extension out of C. For every vector l with entries in ker ψ
there is exactly one C-point y that vanishes modulo ker ψ and has z(y) − z(0) = l. -/
lemma existsUnique_tangentCoords_eq (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hψ : IsSqZeroExt ψ) (l : ι → C)
    (hl : ∀ k : ι, ψ (l k) = 0) :
    ∃! y : mk t ⟶ A, IsInfinitesimal ψ y ∧ tangentCoords z y = l := by
  -- Lift the zero point along `ψ` with prescribed coordinates `l + z(0)`.
  have h_coords : ψ ∘ (l + fun k ↦ PointFn.ofSection (z k) C (0 : mk t ⟶ A).left) =
      (fun s ↦ PointFn.ofSection s C' (map ψ ≫ (0 : mk t ⟶ A).left)) ∘ z := by
    simp [PointFn.isRegularOn_ofSection _ ψ, h_zero_in, hl, funext_iff]
  have h_lift :
      ∃! y : mk t ⟶ mk A.hom,
        map ψ ≫ y.left = map ψ ≫ (0 : mk t ⟶ A).left ∧
        (PointFn.ofSection · C y.left) ∘ z =
          l + fun k ↦ PointFn.ofSection (z k) C (0 : mk t ⟶ A).left :=
    hz _ _ (h_zero_in.comp _) (by simp) h_coords
  refine (existsUnique_congr fun _ ↦ ?_).2 h_lift
  exact OverMorphism.ext_iff.and sub_eq_iff_eq_add

/-- A C-point y that is infinitesimal for the square-zero extension ψ and has coordinates
z(y) − z(0) = 0 is zero; here z are étale coordinates on V, which contains the zero C-point. -/
lemma eq_zero_of_tangentCoords_eq_zero (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ]
    (h_dv : tangentCoords z y = 0) : y = 0 :=
  (hz.existsUnique_tangentCoords_eq h_zero_in hψ 0 (by simp)).unique ⟨hy, h_dv⟩
    ⟨rfl, tangentCoords_zero⟩

end IsEtaleChart

/-! ### Coordinates at 0 -/

end New

end TangentCoords

/-! ## Unramified torsion sections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaGroup
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lifts of morphisms to sections of line bundles, and theta structures on abelian schemes

A morphism `f : X' → X` and an isomorphism `f^* L ≅ L'` induce a map on global sections
`Φ : H⁰(L) → H⁰(L')`. Over a local ring `R`, these maps let translations of an abelian scheme act on
sections of a line bundle. For a theta structure on `N` indexed by a group `H`, it also gives a
bound on the exponent of `K([N])`, under further hypotheses.

## Main definitions and results

* `New.Variety.IsSectionLift`: `Φ` comes from some isomorphism `f^* L ≅ L'`;
  `New.Variety.IsTranslationLift` is the case of a translation; `New.Variety.coordSection` is the
  `j`-th coordinate section of a linear system.
* `New.Variety.exists_isSectionLift`, `New.Variety.IsSectionLift.picClass_eq`: a lift exists when
  `[L'] = f^* [L]`, and only then.
* `New.Variety.IsTranslationLift.mul`, `New.Variety.IsTranslationLift.pow`,
  `New.Variety.exists_isTranslationLift_iff`: lifts of translations multiply, and the translation by
  `z` lifts to `L`, over a local ring `R`, exactly when the pairing `New.Pic.pairing` of `[L]`
  vanishes on `z` and the identity, that is, when `z` lies in the kernel `K([L])`.
* `New.Variety.IsThetaStructure`: a linear system with coordinates indexed by a group `H`, permuted
  up to a cocycle by lifts of the maps `y ↦ ± y + η s`.
* `New.Variety.IsThetaStructure.pull_eq_of_picClass_eq`: rigidity of theta structures along a
  homomorphism.
* `New.Variety.IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift`: the order of `H` kills
  every section whose translation lifts to `N`, when `N` is a projective embedding; over a local
  ring these are the sections in `K([N])`.

Notions from other files:
* `New.LineBundle.pull`: the pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover
  p⁻¹U_i and transition functions p*g_ij.
* `New.LineBundle.IsLinearSystem`: L is a linear system, the model being g_ij = s_j / s_i on
  U_i = {s_i ≠ 0} for sections s_i without common zero.
* `New.HasConstFunctions`: for s : X → S, a function regular on all of X takes equal values at two
  ring-valued points with the same image under s.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.UniversalFamily` for sources.
-/

namespace New.Variety

/-!
## Lifts of a morphism to global sections

A line bundle `New.LineBundle` is a cover `U i` with a cocycle `g i j` of functions on ring-valued
points (`New.PointFn`); a section `s` (`IsSection`) has each `s i` regular on `U i` (`IsRegularOn`),
with `s i = g i j * s j` on `U i ∩ U j`; it lies in `H0` if also `s i = 0` off `U i`; an isomorphism
`M ≅ L` is a frame (`New.LineBundle.IsFrame`) of `L.mul M.inv`.
-/

section SectionLifts

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.AddMonObj

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {X : Over (Spec (CommRingCat.of R))} {X' : Over (Spec (CommRingCat.of R'))} {ι κ : Type}
  (L' : LineBundle X'.left κ) (L : LineBundle X.left ι) (f : X'.left ⟶ X.left)
  (Φ : L.H0 R → L'.H0 R') {Y : Over (Spec (CommRingCat.of R))} (F : Y ⟶ X) (h : L.IsLinearSystem)
  {N : LineBundle Y.1 κ} (φ : R →+* R') (hf : f ≫ X.hom = X'.hom ≫ Spec.map (CommRingCat.ofHom φ))
  {M : LineBundle X'.left ι} (e : M = L.pull f)

variable {L' L f Φ}

/-! ### Construction of lifts -/

/-! ### Composition, uniqueness and injectivity -/

attribute [local simp] _root_.GRHReadable.New.Variety.H0_smul
/-- The pull-back of the `i`-th coordinate section of `L` is the `i`-th coordinate section of the
pulled-back linear system `M`, where `e : M = L.pull f`. -/
lemma pullSections_coordSection (i : ι) :
    pullSections φ hf e (coordSection h i) = coordSection (e ▸ h.pull f) i := by
  aesop

end SectionLifts

/-!
## Lifts of translations and theta structures

Rigidity and the bound on `K([N])` reduce to `New.Variety.IsThetaStructure.pull_eq_of_intertwines`.
-/

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FlatClosure
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat families of ideals cut out by points and the flat closure of theta points

An ideal of polynomials is cut out by points in the chart `c` if it contains `X c - 1`, the forms of
degree `r ^ j` have prescribed ranks modulo the ideal, and its forms of degree `r ^ j` with `j ≤ i`
are those that vanish at given points. When the points are the images of the same `A`-valued points,
such ideals fit into a flat family over `A`, and a degree bound for monomial ideals shows that
finitely many degrees suffice.

## Main definitions and results

* `New.Variety.ThetaNull.IsCutDegree`, `New.Variety.ThetaNull.eventually_isCutDegree`: for every
  large enough `d`, a monomial ideal with at most `σ i` standard monomials of degree `r ^ i` for all
  `i ≤ d` has at most `σ i` of them in every degree `r ^ i`.
* `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`: let `I₀` and the `I n` be cut out by the
  images of the same `A`-valued points along a local map `φ` and jointly injective maps `ψ n` to one
  field `K`, with `r > 1` and `i` such a bound. Let `T` be the polynomials over `A` that map into
  every `I n`. Then `I₀` is the reduction of `T`, and the quotient by `T` is flat.
* `New.Variety.ThetaNull.IsCutOutAt`: at a field-valued point `t` of `S`, the vanishing ideals of a
  set `Z` in the affine charts are cut out (`New.Variety.ThetaNull.IsCutOut`) by the values at `t`
  of given maps `P a` from `S` to projective space.
* `New.Variety.ThetaNull.exists_isFlatClosure`: for points `θ n z` of projective space over complex
  points `η n` of a reduced `S`, cut out (`New.Variety.ThetaNull.IsCutOutAt`) at each `η n` by
  linear systems `P`, with `r > 1` and `i` a degree bound (`New.Variety.ThetaNull.IsCutDegree`),
  where every point of `S` specialises to a geometric point at which some set is cut out, the
  reduced closure of the points over a finite dense set of the `η n` is flat over `S`, and every
  point of `S` specialises to a geometric point with reduced fibre.

Notions from other files:
* `AddSemigroupIdeal (J →₀ ℕ)` (Mathlib): a set of exponents that is closed under adding any
  exponent, that is, a monomial ideal.
* `New.LineBundle` with `New.LineBundle.IsLinearSystem`: a map from a scheme to projective space,
  given by charts and the ratios of coordinates on them.
* `New.IsDenseFamily`: a family of complex points of a scheme whose images are dense.
* `New.Variety.AllSpecializeTo`: every point of a scheme S specialises to the image of some point
  over an algebraically closed field that satisfies a property Q of field-valued points.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

namespace New.Variety.ThetaNull

/-!
## Ideals cut out by points and a degree bound for monomial ideals

Commutative algebra for flat families of ideals cut out by points. Polynomials are in finitely many
variables `J`. Monomials are exponents `J →₀ ℕ`, and a monomial outside a monomial ideal is called
standard.

The idea: explicit determinants give forms in `T` with all needed leading monomials. Division by
them shows that the standard monomials span, and ranks give freeness.
-/

section CutOutIdeals

open _root_.AddSemigroupIdeal _root_.Finsupp _root_.GRHReadable.Set _root_.Set

variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [IsLocalHom φ]

/-! ### A degree bound for monomial ideals -/

open _root_.MvPolynomial _root_.Module _root_.Submodule _root_.Ideal.Quotient _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.GRHReadable.Finite _root_.Finite _root_.Set.Finite _root_.Module.Finite

/-! ### Flatness -/

/-- Division with remainder. Let `φ : A →+* k` be a local homomorphism to a field. If every exponent
in `W` leads the nonzero reduction along `φ` of a form in `T`, then modulo any ideal `I` containing
the image of `T` the monomials of degree `d` outside `W` span the forms of degree `d`. -/
lemma imageMod_homogeneousSubmodule_eq [Finite J] (o : MonomialOrder J) {W : Set (J →₀ ℕ)}
    (h_lead : ∀ m ∈ W, ∃ g ∈ T,
      m = o.degree (g.map φ) ∧ g.IsHomogeneous m.degree ∧ m ∈ (g.map φ).support)
    {B : Type} [CommRing B] (ρ : A →+* B) {I : Ideal (MvPolynomial J B)}
    (hI : ∀ f ∈ T, f.map ρ ∈ I) :
    imageMod I (homogeneousSubmodule J B d) =
      imageMod I (restrictSupport B (degree ⁻¹' {d} \ W)) := by
  classical
  -- The coefficients of the chosen forms `g m` at the exponents in `W` form an invertible matrix,
  -- so subtracting a combination of the `g m` from a form `f` removes all its monomials in `W`.
  let V : Set (J →₀ ℕ) := degree ⁻¹' {d} ∩ W
  have h_choice (m : V) : ∃ g ∈ T, (m : J →₀ ℕ) = o.degree (g.map φ) ∧ g.IsHomogeneous d ∧
      (g.map φ).coeff (m : J →₀ ℕ) ≠ 0 := by
    obtain ⟨hm_deg, hmW⟩ := m.prop
    obtain ⟨g, hgT, hg_lead, hg_form, hg_supp⟩ := h_lead m hmW
    rw [mem_singleton_iff.mp hm_deg] at hg_form
    exact ⟨g, hgT, hg_lead, hg_form, MvPolynomial.mem_support_iff.mp hg_supp⟩
  choose g hgT hg_lead hg_form hg_coeff using h_choice
  refine (map_mono restrictSupport_le_homogeneousSubmodule).antisymm' ?_
  rintro x ⟨f, hf, hfx⟩
  let G : Matrix V V A := of fun m m' : V ↦ (g m).coeff m'.val
  -- Modulo `φ` the matrix is lower triangular for the monomial order, with nonzero diagonal.
  have h_tri (m m' : V) (h_lt : o.toSyn m.val < o.toSyn m'.val) : φ (G m m') = 0 := by
    rw [hg_lead m] at h_lt
    simpa [G, coeff_map] using o.coeff_eq_zero_of_lt h_lt
  have h_diag (m : V) : φ (G m m) ≠ 0 := by simpa [G, coeff_map] using hg_coeff m
  have h_det : IsUnit (φ G.det) := by
    let synOrder : LinearOrder (J →₀ ℕ) := o.toSyn.linearOrder
    rw [φ.map_det, det_of_isLowerTriangular (φ.mapMatrix G) h_tri]
    exact (Finset.prod_ne_zero_iff.mpr fun m _ ↦ h_diag m).isUnit
  -- `φ` is a local homomorphism, so `G.det` itself is a unit.
  have hG_det : IsUnit G.det := .of_map φ G.det h_det
  have hG : IsUnit (ρ.mapMatrix G) := (G.isUnit_iff_isUnit_det.mpr hG_det).map ρ.mapMatrix
  obtain ⟨c, hc⟩ : ∃ c : V → B, c ᵥ* ρ.mapMatrix G = fun m : V ↦ f.coeff m.val :=
    vecMul_surjective_iff_isUnit.mpr hG fun m : V ↦ f.coeff m.val
  have h_form : f - ∑ m : V, c m • (g m).map ρ ∈ homogeneousSubmodule J B d :=
    sub_mem hf (sum_smul_mem _ c fun m _ ↦ (hg_form m).map ρ)
  refine ⟨f - ∑ m : V, c m • (g m).map ρ, (mem_restrictSupport_iff B).mpr fun a ha ↦ ?_, ?_⟩
  · have ha_deg : a ∈ degree ⁻¹' {d} := (h_form.degree_eq_sum_deg_support ha).symm
    -- If `a ∈ W`, the choice of `c` makes the coefficient at `a` vanish.
    refine ⟨ha_deg, fun haW ↦ ?_⟩
    have h_coeff : ∑ m : V, c m * ρ ((g m).coeff a) = f.coeff a := by
      simpa [vecMul_eq_sum, G] using congrFun hc ⟨a, ha_deg, haW⟩
    simp [← h_coeff, coeff_map, coeff_sum, coeff_smul] at ha
  · -- The forms `g m` lie in `T`, so their images lie in `I` and vanish modulo `I`.
    have h_sum : ∑ m : V, c m • (g m).map ρ ∈ I :=
      sum_mem fun m _ ↦ Submodule.smul_of_tower_mem I _ (hI (g m) (hgT m))
    rwa [AlgHom.toLinearMap_apply, map_sub, mkₐ_eq_mk, eq_zero_iff_mem.mpr h_sum, sub_zero]

/-- Let `I` be cut out by the points `p a` in the chart `c` (`IsCutOut`: ranks `σ j` in the
degrees `r ^ j`, vanishing conditions up to the degree `r ^ i`). Monomials `μ b`, `b < n`, of a
degree `r ^ j` with `j ≤ i` are dependent modulo `I` iff the `n × n` determinant of their values at
`n` of the points `p a` vanishes for every choice of the `n` points (repetitions allowed). -/
lemma IsCutOut.minors_eq_zero_iff {r i j n : ℕ} {σ : ℕ → ℕ} {c : J} {p : ι → J → k}
    {I : Ideal (MvPolynomial J k)} (hI : IsCutOut r i σ c p I) (hj : j ≤ i) {μ : Fin n → J →₀ ℕ}
    (hμ : ∀ b : Fin n, (μ b).degree = r ^ j) :
    (∀ a : Fin n → ι, (of fun s b : Fin n ↦ eval (p (a s)) (monomial (μ b) 1)).det = 0) ↔
      ¬LinearIndependent k fun b : Fin n ↦ mkₐ k I (monomial (μ b) 1) := by
  -- A combination of the monomials lies in `I` iff it vanishes at all the points.
  have h_rel (t : Fin n → k) : ∑ b : Fin n, t b • mkₐ k I (monomial (μ b) 1) = 0 ↔
      ∑ b : Fin n, t b • (fun x : ι ↦ eval (p x) (monomial (μ b) 1)) = 0 := by
    have h_form : ∑ b : Fin n, t b • monomial (μ b) (1 : k) ∈ homogeneousSubmodule J k (r ^ j) :=
      sum_smul_mem _ t fun b _ ↦ isHomogeneous_monomial 1 (hμ b)
    simp_rw [← map_smul (mkₐ k I)]
    rw [← map_sum, mkₐ_eq_mk, eq_zero_iff_mem, hI.mem_iff_vanish j hj _ h_form]
    simp [funext_iff]
  refine (New.det_eval_eq_zero_iff_not_linearIndependent
    (v := fun b x ↦ eval (p x) (monomial (μ b) 1))).trans ?_
  simp only [Fintype.linearIndependent_iff, h_rel]

/-- Suppose `I`, an ideal of polynomials over `k` in the variables `J`, is cut out in the chart `c`
by the points `ρ ∘ P a` in the sense of `IsCutOut r i σ c`. This means `X c - 1 ∈ I`, forms of
degree `r ^ j` span a space of dimension `σ j` modulo `I`, and for `j ≤ i` the forms of degree
`r ^ j` in `I` are exactly those that vanish at all the points `ρ ∘ P a`. For `j ≤ i`, take
`σ j + 1` monomials `μ` of degree `r ^ j` and `σ j` of the points `P (a s)`, and form their
`cofactorForm`: the determinant whose first row is the monomials and whose other rows are their
values at the points, expanded along the first row. Its image under `ρ` lies in `I`. -/
lemma IsCutOut.map_cofactorForm_mem [Finite J]
    {ρ : A →+* k} {r i j : ℕ} {σ : ℕ → ℕ} {c : J} {P : ι → J → A}
    {I : Ideal (MvPolynomial J k)} (hI : IsCutOut r i σ c (fun a : ι ↦ ρ ∘ P a) I) (hj : j ≤ i)
    (a : Fin (σ j) → ι) {μ : Fin (σ j + 1) → J →₀ ℕ}
    (hμ : ∀ b : Fin (σ j + 1), (μ b).degree = r ^ j) :
    MvPolynomial.map ρ (cofactorForm (fun s : Fin (σ j) ↦ P (a s)) μ) ∈ I := by
  -- Modulo `I` the forms have rank `σ j` only, so the monomials are dependent.
  have h_dep : ¬LinearIndependent k fun b ↦ mkₐ k I (monomial (μ b) 1) := by
    intro h_indep
    let v (b : Fin (σ j + 1)) : imageMod I (homogeneousSubmodule J k (r ^ j)) :=
      ⟨mkₐ k I (monomial (μ b) 1), mem_map_of_mem (isHomogeneous_monomial 1 (hμ b))⟩
    have hv : LinearIndependent k v := .of_comp (Submodule.subtype _) h_indep
    simpa [hI.rank] using hv.fintype_card_le_finrank
  -- The cofactor form is a combination of monomials of degree `r ^ j`.
  have h_form : (cofactorForm (fun s : Fin (σ j) ↦ P (a s)) μ).IsHomogeneous (r ^ j) :=
    sum_smul_mem (homogeneousSubmodule J A _) _ fun l _ ↦ isHomogeneous_monomial 1 (hμ l)
  refine (hI.mem_iff_vanish j hj _ (h_form.map ρ)).mpr fun x ↦ ?_
  -- The value of the form at a point `x` is the minor at the points `x, a 0, a 1, …`, expanded
  -- along its first row.
  calc eval (ρ ∘ P x) (MvPolynomial.map ρ (cofactorForm (fun s ↦ P (a s)) μ))
    _ = ∑ l : Fin (σ j + 1), (-1) ^ (l : ℕ) * eval (ρ ∘ P x) (monomial (μ l) 1) *
          (of fun s b : Fin (σ j) ↦ eval (ρ ∘ P (a s)) (monomial (μ (l.succAbove b)) 1)).det := by
      simp [cofactorForm, smul_eq_C_mul, mul_rotate (det _), Function.comp_def, RingHom.map_det,
        Matrix.map, map_eval]
    _ = (of fun s b : Fin (σ j + 1) ↦ eval (ρ ∘ P (vecCons x a s)) (monomial (μ b) 1)).det := by
      rw [det_succ_row_zero]
      rfl
    _ = 0 := (hI.minors_eq_zero_iff hj hμ).mpr h_dep (vecCons x a)

/-- Let `φ : A →+* k` be a local homomorphism to a field, and let `I₀` be cut out in chart `c` by
the points `φ ∘ P a` (`IsCutOut`: `X c - 1 ∈ I₀`, the forms of degree `r ^ j` have rank `σ j` modulo
`I₀`, with the vanishing condition for `j ≤ i`). Let `T` reduce into `I₀`, let `j ≤ i`, and let `T`
contain the cofactor form (the determinant with first row the monomials, other rows their values at
the points) of any `σ j + 1` monomials of degree `r ^ j` at any `σ j` of the `P a`. Then at most
`σ j` monomials of degree `r ^ j` are not leading exponents of `T`. -/
lemma IsCutOut.ncard_diff_leadingExponents_le [Finite J]
    (o : MonomialOrder J) {r i j : ℕ} {σ : ℕ → ℕ} {c : J}
    {P : ι → J → A} {I₀ : Ideal (MvPolynomial J k)}
    (hI₀ : IsCutOut r i σ c (fun a : ι ↦ φ ∘ P a) I₀) (hj : j ≤ i)
    (h_reduce : ∀ f ∈ T, MvPolynomial.map φ f ∈ I₀)
    (h_cofactor : ∀ (a : Fin (σ j) → ι) (μ : Fin (σ j + 1) → J →₀ ℕ),
      (∀ b : Fin (σ j + 1), (μ b).degree = r ^ j) →
        cofactorForm (fun s : Fin (σ j) ↦ P (a s)) μ ∈ T) :
    (degree ⁻¹' {r ^ j} \ (leadingExponents φ T o).carrier).ncard ≤ σ j := by
  classical
  -- Choose `σ j` standard (not leading) monomials `e b` independent modulo `I₀`, and points `a`
  -- at which their minor is nonzero. Suppose that a standard monomial `m` is not among them.
  let std : Set (J →₀ ℕ) := degree ⁻¹' {r ^ j} \ (leadingExponents φ T o).carrier
  have h_fin : Finite std := (finite_of_degree_eq (r ^ j)).sdiff
  have h_div : imageMod I₀ (homogeneousSubmodule J k (r ^ j)) =
      imageMod I₀ (restrictSupport k std) :=
    imageMod_homogeneousSubmodule_eq φ T o (fun _ hm ↦ hm) φ h_reduce
  obtain ⟨e, he⟩ : ∃ e : Fin (σ j) → std,
      LinearIndependent k fun b ↦ mkₐ k I₀ (monomial (e b) 1) := by
    rw [← hI₀.rank j, h_div]
    exact exists_independent_monomials I₀ std
  have h_std_deg (m : J →₀ ℕ) (hm : m ∈ std) : m.degree = r ^ j := hm.left
  obtain ⟨a, ha⟩ : ∃ a : Fin (σ j) → ι,
      (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b) 1)).det ≠ 0 := by
    by_contra! h_zero
    exact (hI₀.minors_eq_zero_iff hj fun b ↦ h_std_deg _ (e b).prop).mp h_zero he
  -- It suffices that every standard monomial is among the `e b`.
  suffices h_surj : Function.Surjective e by
    simpa using Nat.card_le_card_of_surjective e h_surj
  intro m
  by_contra! hm
  -- `g` is the cofactor form of `m` and the `e b`.
  let μ : Fin (σ j + 1) → J →₀ ℕ := vecCons m fun b ↦ e b
  have hμ (l : Fin (σ j + 1)) : μ l ∈ std := l.cases m.prop fun b ↦ (e b).prop
  let g : MvPolynomial J A := cofactorForm (fun s ↦ P (a s)) μ
  have hg_std : g ∈ restrictSupport A std :=
    sum_smul_mem _ _ fun l _ ↦ (monomial_mem_restrictSupport A).mpr (.inl (hμ l))
  have hg_mem : g ∈ T := h_cofactor a μ fun l ↦ h_std_deg _ (hμ l)
  -- As `m` is not among the `e b`, the coefficient of `m` in the reduction of `g` is the minor of
  -- the `e b` at the points `a`, which is nonzero.
  have h_coeff : (g.map φ).coeff m = (of fun s b ↦ eval (φ ∘ P (a s)) (monomial (e b) 1)).det := by
    simp [g, cofactorForm, μ, Fin.sum_univ_succ, SetCoe.ext_iff, hm, coeff_map, RingHom.map_det,
      Matrix.map, map_eval, coeff_sum, coeff_smul, coeff_monomial]
  have hg_ne : (g.map φ).coeff m ≠ 0 := h_coeff.trans_ne ha
  -- So the reduction has a leading exponent; it is leading, yet occurs in `g`, so is standard.
  have h_top : o.degree (g.map φ) ∈ (g.map φ).support :=
    o.degree_mem_support (ne_zero_iff.mpr ⟨m, hg_ne⟩)
  obtain ⟨h_deg, h_not_lead⟩ : o.degree (g.map φ) ∈ std := hg_std (support_map_subset _ g h_top)
  have hg_form : g.IsHomogeneous (o.degree (g.map φ)).degree := by
    rw [mem_singleton_iff.mp h_deg]
    exact restrictSupport_le_homogeneousSubmodule hg_std
  exact h_not_lead ⟨g, hg_mem, rfl, hg_form, h_top⟩

/-- Let `φ : A → k` be a local homomorphism to a field, let the maps `ψ n : A → K` have no common
nonzero kernel element, let `1 < r`, and let `i` be a degree bound for the counts `σ`
(`IsCutDegree J i r σ`). Assume that `I₀` is cut out (`IsCutOut`) in the chart `c` by the points
`φ (P a)`, with ranks `σ` and the vanishing condition up to degree `r ^ i`, and that each `I n` is
cut out in the same way by the points `ψ n (P a)`. Then the ideal `T`, consisting of the polynomials
`f` over `A` with `ψ n f ∈ I n` for every `n`, generates `I₀` along `φ`, and `A[X] ⧸ T` is flat over
`A`. -/
lemma eq_map_and_flat_of_isCutOut [Finite J]
    [Field K] {ψ : κ → A →+* K} {r i : ℕ} {σ : ℕ → ℕ} {c : J}
    {I₀ : Ideal (MvPolynomial J k)} (hψ : ∀ a : A, (∀ n : κ, ψ n a = 0) → a = 0) (hr : 1 < r)
    (h_degree : IsCutDegree J i r σ) {P : ι → J → A} {I : κ → Ideal (MvPolynomial J K)}
    (hI₀ : IsCutOut r i σ c (fun a : ι ↦ φ ∘ P a) I₀)
    (hI : ∀ n : κ, IsCutOut r i σ c (fun a : ι ↦ ψ n ∘ P a) (I n))
    (hT : ∀ f : MvPolynomial J A, f ∈ T ↔ ∀ n : κ, MvPolynomial.map (ψ n) f ∈ I n) :
    I₀ = T.map (MvPolynomial.map φ) ∧
      Flat A (MvPolynomial J A ⧸ T) := by
  -- Fix a monomial order. Call an exponent leading if it leads the nonzero reduction of a form in
  -- `T₀ = T ⊓ φ⁻¹ I₀`, else standard. In degrees `r ^ j` the standard monomials span modulo `T₀`
  -- (division) and number at most `σ j` (determinants), so are independent modulo `I₀` and `T`;
  -- both claims follow.
  obtain ⟨o⟩ : Nonempty (MonomialOrder J) := by
    -- any linear order of `J` gives the lexicographic monomial order (`J` is finite)
    obtain ⟨linOrder, -⟩ := exists_wellFoundedLT (α := J)
    exact ⟨MonomialOrder.lex⟩
  let T₀ : Ideal (MvPolynomial J A) := T ⊓ I₀.comap (map φ)
  have hT₀_le : T₀ ≤ T := inf_le_left
  have h_reduce₀ (f : MvPolynomial J A) (hf : f ∈ T₀) : map φ f ∈ I₀ :=
    Ideal.mem_comap.mp (Ideal.mem_inf.mp hf).2
  let lead : AddSemigroupIdeal (J →₀ ℕ) := leadingExponents φ T₀ o
  let std (d : ℕ) : Set (J →₀ ℕ) := degree ⁻¹' {d} \ lead.carrier
  have h_fin (d : ℕ) : Finite (std d) := (finite_of_degree_eq d).sdiff
  have h_div {d : ℕ} {R : Type} [CommRing R] (ρ : A →+* R) {N : Ideal (MvPolynomial J R)}
      (hN : ∀ f ∈ T₀, map ρ f ∈ N) :
      imageMod N (homogeneousSubmodule J R d) = imageMod N (restrictSupport R (std d)) :=
    imageMod_homogeneousSubmodule_eq φ T₀ o (fun _ hm ↦ hm) ρ hN
  have h_rank₀ (j : ℕ) : σ j = finrank k (imageMod I₀ (restrictSupport k (std (r ^ j)))) := by
    rw [← h_div φ h_reduce₀, hI₀.rank]
  have h_rank (n : κ) (j : ℕ) :
      σ j = finrank K (imageMod (I n) (restrictSupport K (std (r ^ j)))) := by
    rw [← h_div (ψ n) fun f hf ↦ (hT f).mp (hT₀_le hf) n, (hI n).rank]
  -- Key step: at most `σ j` monomials of degree `r ^ j` are standard. By `h_degree`, `j ≤ i`
  -- suffices, and then the cofactor forms lie in `T₀`.
  have h_card : ∀ j : ℕ, (std (r ^ j)).ncard ≤ σ j := by
    refine h_degree lead fun j hj ↦ ?_
    exact hI₀.ncard_diff_leadingExponents_le φ T₀ o hj h_reduce₀ fun a μ hμ ↦
      ⟨(hT _).mpr fun n ↦ (hI n).map_cofactorForm_mem hj a hμ, hI₀.map_cofactorForm_mem hj a hμ⟩
  have h_chart : X c - 1 ∈ T₀ := by simp [T₀, hT, (hI _).X_sub_one_mem, hI₀.X_sub_one_mem]
  -- Spanning: along any `ρ : A →+* R` and modulo any `N` containing the image of `T₀`, a
  -- polynomial is homogenised by `X c`, which is `1` modulo `N`, and then divided.
  have h_span {R : Type} [CommRing R] {ρ : A →+* R} {N : Ideal (MvPolynomial J R)} {j : ℕ}
      {x : MvPolynomial J R} (hN : ∀ f ∈ T₀, map ρ f ∈ N) (hx : x.totalDegree ≤ j) :
      ∃ s ∈ restrictSupport R (std (r ^ j)), mkₐ R N s = mkₐ R N x := by
    have h_one : mkₐ R N (X c) = 1 := Ideal.Quotient.eq.mpr (by simpa using hN _ h_chart)
    obtain ⟨G, hG, hGx⟩ :=
      exists_homogenization (isHomogeneous_X R c) x (hx.trans (Nat.lt_pow_self hr).le)
    exact (h_div ρ hN).le ⟨G, hG, hGx _ h_one⟩
  -- Independence over `A`: the standard monomials are independent modulo each `I n`, so the
  -- coefficients of a relation modulo `T` are killed by every `ψ n`.
  have h_free {j : ℕ} {s : MvPolynomial J A} (hs : s ∈ restrictSupport A (std (r ^ j)))
      (hsT : s ∈ T) : s = 0 := by
    refine s.ext 0 fun m ↦ hψ (s.coeff m) fun n ↦ ?_
    have h_map : map (ψ n) s = 0 := eq_zero_of_ncard_le_finrank ((h_card j).trans_eq (h_rank n j))
      (fun _ h ↦ hs (support_map_subset _ _ h)) ((hT s).mp hsT n)
    simp [← coeff_map, h_map]
  -- An `f ∈ T` has remainder `0` modulo `T₀`, so lies in `T₀`, and its reduction lies in `I₀`.
  have h_le : T.map (map φ) ≤ I₀ := by
    refine T.map_le_of_le_comap fun f hf ↦ ?_
    obtain ⟨s, hs, hsf⟩ :=
      h_span (ρ := RingHom.id A) (N := T₀) (by simp [MvPolynomial.map_id]) f.totalDegree.le_refl
    have hs0 : s = 0 :=
      h_free hs ((T.sub_mem_iff_left hf).mp (hT₀_le (Ideal.Quotient.eq.mp hsf)))
    rw [hs0, map_zero, eq_comm, mkₐ_eq_mk, eq_zero_iff_mem] at hsf
    exact Ideal.mem_comap.mpr (h_reduce₀ f hsf)
  refine ⟨h_le.antisymm' fun f hf ↦ ?_, ?_⟩
  · -- The remainder of `f ∈ I₀` modulo the image of `T` lies in `I₀`, so is zero.
    obtain ⟨s, hs, hsf⟩ :=
      h_span (N := T.map (map φ)) (fun g hg ↦ T.mem_map_of_mem (map φ) (hT₀_le hg))
        f.totalDegree.le_refl
    have hs0 : s = 0 := eq_zero_of_ncard_le_finrank ((h_card _).trans_eq (h_rank₀ _)) hs
      ((sub_mem_iff_left _ hf).mp (h_le (Ideal.Quotient.eq.mp hsf)))
    rwa [hs0, map_zero, eq_comm, mkₐ_eq_mk, eq_zero_iff_mem] at hsf
  · -- The standard monomials of the degrees `r ^ j` span modulo `T` and are independent.
    exact flat_of_exists_restrictSupport_of_eq_zero T (S := fun j ↦ std (r ^ j))
      (fun j x hx ↦ h_span (ρ := RingHom.id A)
        (fun f hf ↦ by simpa [MvPolynomial.map_id] using hT₀_le hf) hx)
      (fun j s hs hsT ↦ h_free hs hsT)

end CutOutIdeals

/-!
## The flat projective closure of a dense family of theta points

A map to projective space is a line bundle `New.LineBundle` with `New.LineBundle.IsLinearSystem`.
Its transition functions `transition i j` are the ratios of coordinates `s j / s i` on the chart
`opens i`. `New.LineBundle.IsHomogeneousCoords` gives the homogeneous coordinates of a point.
`New.IsSeparatingFamily ξ` adds to `New.IsDenseFamily ξ` that the scheme is reduced.
-/

section FlatClosure

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.GRHReadable.New.LineBundle _root_.MvPolynomial _root_.AlgebraicGeometry.Scheme _root_.RingHom _root_.AlgebraicGeometry.Flat _root_.RingHom.Flat _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn

/-- Complex points `x v` of a complex scheme `X`, with homogeneous coordinates `θ v`, are dense if
in each chart `c` a polynomial vanishing at all the `θ v` with `θ v c ≠ 0`, scaled to `θ v c = 1`,
lies in the ideal of the chart. -/
lemma isDenseFamily_of_isChartPresentation {J W : Type} {X : Scheme} {L : LineBundle X J}
    {s : X ⟶ Spec (CommRingCat.of ℂ)} {u : ∀ c : J, MvPolynomial J ℂ →+* Γ(X, L.opens c)}
    (hu : ∀ c : J, IsChartPresentation L s c (u c)) {x : W → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hx_over : ∀ v : W, x v ≫ s = 𝟙 (Spec (CommRingCat.of ℂ))) {θ : W → J → ℂ}
    (hx : ∀ v : W, L.IsHomogeneousCoords (x v) (θ v))
    (h_ideal : ∀ c : J,
      ⨅ v ∈ {v ∈ Set.range θ | v c ≠ 0}, ker (MvPolynomial.eval (v · / v c)) ≤ ker (u c)) :
    IsDenseFamily x := by
  -- Otherwise a basic open set of some `u c f` contains a point `y` and misses all the `x v`.
  -- Then `f` vanishes at the `θ v`, so `u c f = 0` and the basic open set is empty.
  show ∀ y : X, y ∈ closure (Set.range fun v : W ↦ x v (IsLocalRing.closedPoint ℂ))
  intro y
  by_contra hy
  obtain ⟨c, hc⟩ := TopologicalSpace.IsOpenCover.exists_mem (cover L) y
  -- the open complement of the closure of the points
  let V : X.Opens :=
    ⟨(closure (Set.range fun v : W ↦ x v (IsLocalRing.closedPoint ℂ)))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨f, hf_sub, hf_y⟩ :
      ∃ f : MvPolynomial J ℂ, X.basicOpen (u c f) ≤ V ∧ y ∈ X.basicOpen (u c f) :=
    (hu c).surjective.exists.1 ((hu c).isAffineOpen.exists_basicOpen_le (V := V) ⟨y, hy⟩ hc)
  have hf_vanish (v : W) (hv : θ v c ≠ 0) : MvPolynomial.eval (θ v · / θ v c) f = 0 := by
    by_contra hf_v
    obtain ⟨h_lands_iff, h_ratio⟩ := hx v c
    have h_in : LandsIn (x v) (L.opens c) := h_lands_iff.2 hv.isUnit
    have h_value : ofSection (u c f) _ (x v) = MvPolynomial.eval (θ v · / θ v c) f := by
      simp [(hu c).ofSection_eq h_in, hx_over, h_ratio, hv, div_eq_mul_inv]
    have h_basic : LandsIn (x v) (X.basicOpen (u c f)) := by
      rw [landsIn_basicOpen h_in, h_value]
      exact Ne.isUnit hf_v
    exact hf_sub (landsIn_iff_mem.1 h_basic) (subset_closure ⟨v, rfl⟩)
  have hf_zero : u c f = 0 := h_ideal c (by simpa using hf_vanish)
  simp [hf_zero] at hf_y

end FlatClosure

end New.Variety.ThetaNull

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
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

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

/-! ## Linear maps to the adelic torsion module -/

section TorsionMatrix

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.NumberField _root_.Pointwise

variable {E n : Type} [Field E] [NumberField E] [Fintype n] (φ : (n → E) →ₗ[𝓞 E] AdelicTorsion E n)

/-- An `𝓞 E`-linear map `φ` from `Eⁿ` to the torsion module `(𝔸f / Ô)ⁿ` is given by a matrix
`h` of finite adeles: `φ y` is the class of `h y`. Here `frameCoords 1 y` is `y` as an adelic
vector. -/
lemma New.Variety.exists_matrix_torsionClass_eq [DecidableEq n] :
    ∃ h : Matrix n n (𝔸f E), ∀ y : n → E, torsionClass (h *ᵥ frameCoords 1 y) = φ y := by
  -- Column `j` of the matrix is an adelic vector `a` with
  -- `torsionClass (x • a) = φ (Pi.single j x)` for all `x`. It is found by compactness: these are
  -- closed conditions on a compact set, and any finitely many of them can be met by clearing
  -- denominators.
  have h_lift (j : n) (x : E) : ∃ a : n → 𝔸f E, torsionClass a = φ (Pi.single j x) :=
    Quot.exists_rep _
  choose r hr using h_lift
  -- `x ↦ torsionClass (r j x)` is `𝓞 E`-linear
  have h_smul (j : n) (c : 𝓞 E) (y : E) :
      torsionClass (c • r j y) = torsionClass (r j (c • y)) := by
    rw [map_smul, hr, hr, ← map_smul, ← Pi.single_smul]
  have h_column (j : n) :
      ∃ a : n → 𝔸f E, ∀ x : E, torsionClass (x • a) = torsionClass (r j x) := by
    -- the condition on `a` for one `x`
    let T (x : E) : Set (n → 𝔸f E) := {a | torsionClass (x • a) = torsionClass (r j x)}
    -- The compact set `C` is the coset of `r j 1` modulo the integral vectors.
    let C : Set (n → 𝔸f E) := r j 1 +ᵥ {x : n → 𝔸f E | ∀ i : n, x i ∈ Ô E}
    have h_compact : IsCompact C :=
      (isCompact_pi_infinite fun _ : n ↦ isCompact_Ô (E := E)).vadd (r j 1)
    -- the complement of `T x` is the preimage under `a ↦ x • a` of the other classes, an open set
    have h_closed (x : E) : IsClosed (T x) := isOpen_compl_iff.mp <|
      (isOpen_preimage_torsionClass {torsionClass (r j x)}ᶜ).preimage (by fun_prop)
    have h_finite (u : Finset E) : (C ∩ ⋂ x ∈ u, T x).Nonempty := by
      -- For a common denominator `m` of the finite set `u`, take `m • r j m⁻¹`.
      obtain ⟨m, hm⟩ :=
        IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 E)) u fun x : E ↦ x
      let v : n → 𝔸f E := (m : 𝓞 E) • r j ((m : 𝓞 E) : E)⁻¹
      have h_coset : torsionClass v = torsionClass (r j 1) := by simp [v, h_smul, Algebra.smul_def]
      have h_cond (x : E) (hx : x ∈ u) : torsionClass (x • v) = torsionClass (r j x) := by
        obtain ⟨b, hb⟩ : ∃ b : 𝓞 E, algebraMap (𝓞 E) E b = (m : 𝓞 E) • x := hm x hx
        -- `x • m = b` is integral, so the left side is the class of `r j (b • m⁻¹) = r j x`
        rw [smul_comm, ← smul_assoc, ← hb, algebraMap_smul, h_smul]
        simp [hb, Algebra.smul_def, ← division_def]
      exact ⟨v, ⟨v - r j 1, fun i ↦ torsionClass_eq_iff.mp h_coset i, add_sub_cancel (r j 1) v⟩,
        mem_biInter h_cond⟩
    obtain ⟨a, -, ha⟩ := h_compact.inter_iInter_nonempty T h_closed h_finite
    exact ⟨a, mem_iInter.mp ha⟩
  choose a ha using h_column
  refine ⟨aᵀ, fun y ↦ ?_⟩
  -- `aᵀ` applied to `y` is `∑ j, y j • a j`; expand `y` in the standard basis.
  calc torsionClass (aᵀ *ᵥ frameCoords 1 y) = ∑ j : n, torsionClass (y j • a j) := by
        simp [← map_sum, mulVec_eq_sum, frameCoords, transpose_transpose a]
    _ = ∑ j : n, φ (Pi.single j (y j)) := by simp only [ha, hr]
    _ = φ y := by rw [← map_sum φ, Finset.univ_sum_single]

end TorsionMatrix

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.Frequencies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums over frequencies

The frequencies are the elements `ν` of a totally complex number field `E`. If `E` has `f` infinite
places, the sum of `∏_v [ν]_v ^ (-3)` over any finite subset of `E` is at most `C ^ f` with
`C = 64 * 38 * e ^ 4`. At an infinite place `[ν]_v` is `(max 1 |ν|_v) ^ 2`, with `|ν|_v` the usual
absolute value, and the finite places together give the norm of the denominator of `ν`. The numbers
with a given denominator `𝔟` lie in `N 𝔟` cosets of the ring of integers, each coset is counted by
small squares, and the sum over `𝔟` is at most the value at `2` of the Dedekind zeta function.

Notions from other files:
* `Φ v`: the chosen complex embedding of `E` that induces the infinite place `v`
  (`PlaceEmbedding E`).
-/

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset

noncomputable section

namespace New

variable {E : Type} [Field E] [NumberField E]

/-- The denominator of `ν`: the ideal of the integers `a` such that `a ν` is integral. -/
def denominator (ν : E) : Ideal (𝓞 E) where
  carrier := {a : 𝓞 E | IsIntegral ℤ (algebraMap (𝓞 E) E a * ν)}
  zero_mem' := by simpa using isIntegral_zero
  add_mem' ha hb := by simpa [add_mul] using IsIntegral.add ha hb
  smul_mem' c a ha := by simpa [mul_assoc] using IsIntegral.mul c.isIntegral_coe ha

/-- The lower left corner `m.1 / 2 + (m.2 / 2) * I` of the square of side `1 / 2` with index
`m`. -/
def squareCorner (m : ℤ × ℤ) : ℂ := ⟨m.1 / 2, m.2 / 2⟩

/-- The index `(⌊2 * z.re⌋, ⌊2 * z.im⌋)` of the square of side `1 / 2` that contains `z`. The
square with index `(a, b)` is `[a / 2, (a + 1) / 2) × [b / 2, (b + 1) / 2)`. -/
def squareIndex (z : ℂ) : ℤ × ℤ := (⌊2 * z.re⌋, ⌊2 * z.im⌋)

end New

end
end GRHReadable
end


