-- Prove2me | Definitions.hex_4a.hex_f4.Def_GRHReadableT159
-- name    : GRHReadableT159
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:47:49.825506+00:00
-- url     : https://prove2.me/theorems/4af4cae9-e944-5059-a5cb-138e7f272dbd
-- title:
--   Definitions bundle GRHReadableT159 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 120 declarations of that development: 36 definitions, 4 inductive types or structures, 9 instances and 71 theorems. The definitions and types are `GRHReadable.New.Data.GluingClasses`, `GRHReadable.New.Data.HasExceptionalOrbits`, `GRHReadable.New.Data.IsHomogeneousOverEntries`, `GRHReadable.New.Data.IsSmallSpecialization`, `GRHReadable.New.Data.LevelReductionsY`, `GRHReadable.New.Data.RowChoice.classRep`, `GRHReadable.New.Data.RowChoice.rows`, `GRHReadable.New.Data.addedDatum`, `GRHReadable.New.Data.borderU`, `GRHReadable.New.Data.chainTamePart`, `GRHReadable.New.Data.columnsY`, `GRHReadable.New.Data.errorUnit`, `GRHReadable.New.Data.firstFactorChar`, `GRHReadable.New.Data.firstFactorCharExp`, `GRHReadable.New.Data.forgetTwist`, `GRHReadable.New.Data.inclY`, `GRHReadable.New.Data.keptColumns`, `GRHReadable.New.Data.lastIndexEquiv`, `GRHReadable.New.Data.lastLevel`, `GRHReadable.New.Data.lastLevelChar`, `GRHReadable.New.Data.lastResidueLevel`, `GRHReadable.New.Data.levelY`, `GRHReadable.New.Data.posEquiv`, `GRHReadable.New.Data.shortRows`, `GRHReadable.New.Data.twistedChiMPow`, `GRHReadable.New.HasWeightNormSqLe`, `GRHReadable.New.HasWeightNormSqLeIf`, `GRHReadable.New.Parameters.standardData`, `GRHReadable.New.Rows.DividedSplitting.productForm`, `GRHReadable.New.Rows.IsModKernelScale`, `GRHReadable.New.Rows.carrierCoeff`, `GRHReadable.New.Rows.classForm`, `GRHReadable.New.Rows.firstColsCoord`, `GRHReadable.New.Rows.inFirstCols`, `GRHReadable.New.Rows.modKernelScale`, `GRHReadable.New.Rows.stackedDet`, `GRHReadable.New.Rows.stackedDetProd`, `GRHReadable.New.Rows.twoSidedSubst`, `GRHReadable.New.Rows.unitModulus`, `GRHReadable.New.blockNumber`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.General.Algebra.LevelModulus`, `Lib.Weil.Lift`, `New.Derivatives.Field.ChosenPlaces`, `New.Derivatives.Vacuum.IntegralVacuum`, `New.Determinant.Twist.FitTwists`, `New.OneLift.ComparisonOperator.DeterminantProducts`, `New.OneLift.ComparisonOperator.ExchangeData`, `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluedLattices`, `New.OneLift.ComparisonOperator.LineCoordinates`, `New.OneLift.TestedForms`, `New.Reduction.Data.AdmissibleData`, `New.Reduction.Data.LevelAndTwists`, `New.Reduction.Data.Magnitudes`, `New.UpperBound.Divisibility.ChainDatumExpansion`, `New.UpperBound.Divisibility.ChainValuation`, `New.UpperBound.Divisibility.MarkedPrimes`, `New.UpperBound.Kernels.DefiniteKernelSize`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.LiftChains`, `New.UpperBound.Objects.RowChain`, `New.UpperBound.Objects.Rows`, `New.UpperBound.Objects.Weights`, `New.UpperBound.Size.ClassCount`, `New.UpperBound.Size.Estimates`.
--
--   **Imports.** It imports the bundles `GRHReadableT144`, `GRHReadableT145` and `GRHReadableT146` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT168`, `GRHReadableT169`, `GRHReadableT170`, `GRHReadableT171`, `GRHReadableT172`, `GRHReadableT173`, `GRHReadableT174`, `GRHReadableT175`, `GRHReadableT176` and `GRHReadableT196`; the statement `GRHReadable.New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero`; the proofs of `GRHReadable.New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le`, `GRHReadable.New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`, `GRHReadable.New.Data.log_classNumber_le`, `GRHReadable.New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero`, `GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` and `GRHReadable.New.Selmer.summand_defect_le_at_place`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_1e.hex_3b.Def_GRHReadableT145
import Definitions.hex_b6.hex_51.Def_GRHReadableT146

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LevelModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `New.modDatum` of indicator functions of classes. Finally it proves a lemma
of algebra: if ∏ (T - a i) = 0 with all a i ≠ 0 and ∏ (S T^k - α i a i^k) = 0 for every k > 0, then
∏ (S - α i) = 0.

## Main definitions and results

* `New.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `New.isSchwartzBruhat_residueDatum`: the function `New.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`New.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `New.Rows.liftFn_eq_residueDatum`, `New.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `New.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `New.exists_rho_finVec_vacElem_eq_sum_modDatum`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `New.modDatum` of the indicator
  functions of classes modulo `𝔪`, with values of `New.stdLattice.selfDualAddChar` as coefficients.
* `New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow`: the lemma of algebra just stated, for S and T in a
  ring that commute with the image of a ring homomorphism from a field K.

Notions from other files:
* `New.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`New.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.New.Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

variable [IsCMField E] (S : LevelPlaces E)

variable {S}

/-- The injectivity in the Chinese remainder theorem: if the ideal of 𝔪 is the product of the
distinct primes u i, two matrices over O_E/𝔪 are equal if and only if their reductions at every
u i are equal. -/
lemma Modulus.matrix_eq_iff_map_modulusResidue_eq {𝔪 : Modulus E} (hu : u.Injective)
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) {a b : Type*} {x y : Matrix a b 𝔪.ResidueRing} :
    x = y ↔
      ∀ i : ι,
        x.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) =
          y.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) := by
  -- Reduce to one pair of entries, with representatives `c`, `d` in the ring of integers.
  simp only [← ext_iff, Matrix.map_apply, forall_comm (α := ι)]
  refine forall₂_congr fun i j ↦ ?_
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ :=
    And.intro (Ideal.Quotient.mk_surjective (x i j)) (Ideal.Quotient.mk_surjective (y i j))
  have h_red (k : ι) (hk : u k ∈ 𝔪.places) (e : 𝓞 E) :
      modulusResidue 𝔪 hk (Ideal.Quotient.mk 𝔪.ideal e) = algebraMap (𝓞 E) (ResField (u k)) e :=
    rfl
  -- `c - d` lies in the product of the distinct primes `u k` iff it lies in each of them.
  simp_rw [← hc, ← hd, h_red, Ideal.Quotient.eq, h𝔪, mem_prod_finPlace_iff hu,
    ← algebraMap_ResField_eq_zero, map_sub, sub_eq_zero]

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

end New

/-!
## Relations for S T^k in positive degree give the relation for S
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts of forms: products of minors, edges, arrows between spaces of forms

This file studies theta lifts between spaces of automorphic forms on unitary groups. Over the reals,
`Ω` assigns operators on a Fock space to the points of a pair of real unitary groups, and `e`, `e'`
are kernels on the two groups; the forms of parameter `l` are those of type `New.typeKernel l s`. A
half edge relates `e` to `e'` through a Fock vector `Φ` and its lifts; an edge does so in both
directions. Edges together with finite data give arrows, data for which the global lift sends forms
to forms. The lift is equivariant under the finite points. The transposed lift is the lift for the
swapped kernel, and the descent `y' ↦ conj (transposed lift of conj y')` is the adjoint of the lift.

## Main definitions and results

* `New.isJointHighest_prod_det_pow_staircaseWeight`: a product of powers of nested minors, one nest
  for each sign, is nonzero, harmonic for both groups, and a highest weight vector for the rows and
  for the columns.
* `New.ParamsCorrespond`, `New.jointHarmonic`: parameters `l`, `l'` that correspond at every
  infinite place, and a chosen product of joint harmonics (`New.IsJointHarmonic`) for them.
* `New.IsHalfEdge`, `New.IsEdge`: `e` is a cusp kernel, and the integral of `⟨Φ, Ω (x, 1) Φ⟩`
  against `conj e` is not zero. The lift with `Φ` of a form of type `e` is a form of type `e'` once
  it has a level. The lift with each polynomial Fock vector is a real convolution of it. An edge has
  this both ways.
* `New.ParamsCorrespond.isEdge_jointHarmonic`: for corresponding parameters the chosen product is
  an edge for the real Weil representation.
* `New.formLift`, `New.IsArrow`: the lift on forms, and the data φ for which it sends forms of type
  e to forms of type e'.
* `New.IsEdge.isArrow`, `New.IsEdge.isForm_star_lift_swap`: an edge tensored with any finite datum
  gives arrows in both directions, and the descent sends forms of type e' to forms of type e.

Notions from other files:
* `New.Space`, `New.Space.lift`: a hermitian space with a point, given by a matrix J over E and x in
  GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places; the theta
  lift h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg of y with datum φ.
* `New.Space.IsForm`, `New.typeKernel`: a form of type e is a bounded automorphic function that
  right convolution (`New.realConv`) with e fixes; `typeKernel l s` is the product over the infinite
  places of the kernels `dsKernel` with parameters l.
* `New.Fock.fockSpace`, `New.Fock.polyVector`, `New.Fock.piTensor`: the Fock space on ℂ^ι with its
  L¹ norm, the vector (polynomial times Gaussian) of a polynomial, and the product of Fock vectors
  in separate variables.
* `New.integratedRep`: for a representation π of U(diag ε) by bounded operators and a function f,
  the operator π(f) with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

## Relation to the literature

Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
-/

noncomputable section

/-!
## Products of minors

Explicit harmonic highest vectors in the polynomial (Fock) model: polynomials in variables
`X (a, c)`, with rows `a : n`, all of sign `1`, and columns `c : r` of signs `s c`.
-/

namespace New

/-!
## Edges: archimedean data for theta lifts

* `New.isHalfEdge_of_oscillatorPair`: a tensor product of joint harmonics for oscillator pairs is a
  half edge.
-/

section Edge

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.MvPolynomial _root_.GRHReadable.New.Fock _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Complex _root_.CompactlySupported _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-! ### Corresponding parameters and the chosen joint harmonic -/

variable {γ γ' l l'}

variable {Ω}

/-! ### Products of joint harmonics are edges -/

/-- If `l`, `l'` correspond (the block rule holds at every infinite place), the Fock vector
`jointHarmonic` is an edge for the real Weil representation `realPairWeil γ γ'` from
`typeKernel l s` to `typeKernel l' t`. Here `jointHarmonic` is the product over places `w` of the
chosen polynomials `jointHarmonicAt`. Being an edge means a half edge for these kernels, and also
for the representation with its groups exchanged and the conjugate kernels in reverse order.
`typeKernel l s` is ∏_w (formal degree)·conj(discrete series coefficient) on U(diag s). -/
theorem ParamsCorrespond.isEdge_jointHarmonic [Nonempty n] [Nonempty n']
    (h_corr : ParamsCorrespond γ γ' l l' s t) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t) (jointHarmonic γ γ' l l' s t) :=
  isEdge_of_isJointHarmonic fun w ↦ isJointHarmonic_jointHarmonicAt (h_corr.isMatch w)

end Edge

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.InnerProductSpace _root_.Submodule _root_.LinearMap

namespace IsArrow

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.IntegralVacuum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The integral vacuum θ°: integrality and bounds of its values, standard data at p

Fix the parameters `P`, the field `E = P.E s` and a hermitian space `V` of rank `n` over it. The
integral vacuum θ° = `New.Parameters.intVacuum` is the vacuum scaled by `vacuumScale ^ n`. The
factor `New.Parameters.vacuumScale` is provided by
`New.Parameters.exists_mul_vacElem_integral_bounded` for the standard space of rank one. To obtain
it, a multiple of the vacuum is written as a sum of translates of one vector. For a standard space,
the values of θ° at the points `New.finVec x` are integral at every prime, have bounded conjugates,
and are not all zero. A vector `f` is read as the function `f y = θ(ϱ(y) f)` of adelic vectors `y`.

## Main definitions and results

* `New.Parameters.IsThetaProduct`, `New.Parameters.exists_isThetaProduct`: a vector whose theta
  function is the product of theta functions of a CM lattice along the resolution of powers of `ζ`,
  that is, along the vectors `ζᵏ / q₁`, `k < q₁`, which form a tight frame of `E` over `K`.
* `New.Parameters.standardData V δ`: the module of standard data at a prime `p`. Its scalars are the
  complex numbers that the `p`-adic place sends to integers, and it is spanned by the translates
  `V.finHeisenbergOp x θ°`, for the `x` with `δ x` integral above `p`.
* `New.Parameters.norm_intVacuum_le_one`: the values of θ° at the points `New.finVec x` are integral
  at every prime.
* `New.Parameters.norm_ringEquiv_intVacuum_le`: their conjugates under the automorphisms of `ℂ` are
  bounded; `New.Parameters.norm_gal_intVacuum_le` is the case of automorphisms over `K`.
* `New.Parameters.norm_dataInner_self_le`: a bound for `f` at these points bounds its squared norm
  `New.Space.dataInner f f`, the mean of `|f y| ^ 2` over adelic vectors modulo rational ones.
* `New.Parameters.exists_isJetConjugate_translates`: the conjugates of the jets of the translates of
  one vector that generates the finite part.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.E`: The field E = K(ζ) obtained from K = ℚ(√-d) by adjoining a primitive root of
  unity ζ of order `P.q₁ s`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.vacElem`: The vacuum: the product of the Gaussian and a twisted indicator of a lattice,
  as an element of 𝒮(V).
* `New.Space.IsStd`: The space `V` is standard: all its signs are `+1` and its point is the identity
  matrix.
-/

noncomputable section

namespace New.Parameters

/-! ## The integral vacuum in rank one -/

/-!
## The integral vacuum θ° and the module of standard data at p

These are the data to which the integrality of jets (`New.Parameters.norm_jet_jetSeries_le_one`)
applies.
-/

section StandardDataDefs

open _root_.NumberField _root_.Valued _root_.Submodule _root_.Fintype

variable {P : Parameters} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε)

/-- Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the
`p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ`
makes integral above `p`. -/
def standardData {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.K) : Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (intVacuum V) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

end StandardDataDefs

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `New.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.

`Gal(ℂ/K)` is the group of automorphisms of `ℂ` over `K = ℚ(√-d)`.
-/

/-!
## Conjugates of the jets of the translates of one vector

The product of copies of the theta function along the vectors `ζᵏ / q₁` (the resolution of powers
of `ζ`) also serves to compute the action of the automorphisms of `ℂ` over `K` on jets.
-/

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.AdmissibleData
attribute [-instance] _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Admissible data

Fix parameters `P : New.Parameters`. The data `D : New.Data P` are the objects that grow with the
length `x` of the prime sum: scales, ranks, the field `E`, the `a`-places and `b`-places, weights,
three primes, and numbers read off from them.

Letters used in comments, and the names in the code:

| letter | code |
|---|---|
| `p₀`, `p₁` | `D.levelPrime 0`, `D.levelPrime 1` |
| `π_M`, `π_N` | `star D.piMBar`, `D.piN` |
| `κ(τ)`, `κ_j(τ)` | `D.weight τ`, `D.liftWeight j τ` |
| `s`, `Δ` | `D.towerExp`, `D.gap` |
| `s_∞`, `s_fin` | `D.jetSize`, `D.primeSum` |

## Main definitions and results

* `New.Data`: the data; `New.Parameters.IsSparse` is the condition on the `b`-places. The scales and
  ranks are asked to lie in ranges only. The data with the exact values are
  `New.Parameters.IsAdmissibleData`; they are admissible for large `x`
  (`New.eventually_exists_data_of_isAdmissibleData`). Sizes are compared in the files `Magnitudes`
  and `Sizes` of this folder.
* `New.Parameters.logLevelMin_mem_Icc`: the lower end `N₋` of the range for the level has logarithm
  between `m log b` and `24 m log b`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`; they determine the field `P.K = ℚ(√-d)`.
* `New.towerDeg s`: the number `3 l₀ 2 ^ s`, where `l₀ = New.l₀ s` is, for `s ≥ 1`, the least power
  of `3` above `27 s`. The modulus `P.q₁ s` is `q₀ * towerDeg s`.
* `P.E s`, `P.Φ s`: the field `E = K(ζ)`, with `ζ` a primitive `q₁`-th root of unity, and its
  infinite places, which form a group isomorphic to `(ℤ/q₁)ˣ`.
* `P.q₂ s`: the number `(q₀ d) ^ (s + 6)`.
-/

noncomputable section

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set
open _root_.Real (exp log)

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The unit of loss `f a log³ b`, with `f` the number of infinite places and `a = x b`. -/
abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

end New.Data

/-! ## The size of `N₋`

The bounds for `N₋` do not involve the level `N`, so they can be used to construct it. -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Logarithmic bounds for the sizes of the data

The class `New.Data.HasLogBound D u F l` says `|F| ≤ exp l` for `u = true` (`New.Data.HasLogUpper`)
and `exp l ≤ F` for `u = false` (`New.Data.HasLogLower`). Instance search computes the exponent `l`
from the shape of `F`, and comparing exponents then proves inequalities between the numbers attached
to the data `D`. A table of the sizes is in `New.Reduction.Data.Sizes`.

## Main definitions and results

* `New.Data.HasLogBound.of_mem_Icc`: a quantity between two others inherits their exponents,
  weakened to a given one. `New.Data.HasLogBound.of_lower_of_upper` weakens the exponents of one
  quantity.
* `New.Data.lt_of_hasLogBound`, `New.Data.le_of_hasLogBound`, `New.Data.nat_lt_of_hasLogBound`,
  `New.Data.nat_le_of_hasLogBound`: an upper exponent of `F` below a lower exponent of `G` gives
  `F < G`, and so also `F ≤ G`. The comparison of exponents is a default argument, a linear problem
  in `log x`, `log x₁`, `log b`, `log log b`, `log log x₁` and `New.Parameters.constantBound` that
  `grind` decides from `New.Data.scale_inequalities`. So `D.le_of_hasLogBound` or
  `D.nat_le_of_hasLogBound` alone proves such an inequality.
* `New.Data.k_add_t_add_one_le_halfGap`: at the end, inequalities and parities of the ranks `m`,
  `k`, `r`, `t`, `n j` and of `halfGap`.

Notions from other files:
* `New.Data P`: the data for the parameters `P = (q₀, d)`, with `q₀` a modulus and `d` a prime,
  among them the scales `x`, `x₁`, `b` (`D.natX`, `D.natX₁`, `D.natB` as natural numbers) with their
  logarithms `logX`, `logX₁`, `logB`, the ranks `m`, `r`, the exponent `s = D.towerExp` with
  `2 ^ s = m ^ 22` and the primes `p₀`, `p₁` (`D.levelPrime`).
* `D.q₁ = q₀ * towerDeg s`: the order of the root of unity that generates the number field
  `E = P.E s` over `K = ℚ(√-d)`; `P.q₂ s = (q₀ d) ^ (s + 6)` is a multiple of `q₁ d`.
* `D.weight`: the weight at the places `D.Φ`; it is `b` on the set `D.bPlaces` of `b`-places and
  `offWeight = a / x₁` elsewhere, where `a = x b`.
-/

noncomputable section

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

/-- If `exp l' ≤ F ≤ exp l`, then `|log F| ≤ max l (-l')`. The upper exponent given here for
`log F` comes from the bound `max l (-l') ≤ 99 log b + exp (max l (-l') - 99 log b)`. -/
instance (priority := low) instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper (Real.log F) (max (99 + Real.log D.logB) (max l (-l') - 99 * D.logB) + 1) := by
  have h_pos : 0 < F := HasLogBound.pos D
  have h_lower : l' ≤ Real.log F :=
    (le_log_iff_exp_le h_pos).2 (D.hasLogLower_iff.1 inferInstance)
  have h_upper : Real.log F ≤ l :=
    (log_le_iff_le_exp h_pos).2 ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))
  have h_abs : |Real.log F| ≤ max l (-l') :=
    abs_le.2 ⟨by linarith [le_max_right l (-l')], h_upper.trans (le_max_left l (-l'))⟩
  -- `y ≤ exp y` for `y = max l (-l') - 99 * logB`
  have h_le : |Real.log F| ≤ 99 * D.logB + exp (max l (-l') - 99 * D.logB) := by
    linarith [add_one_le_exp (max l (-l') - 99 * D.logB)]
  exact hasLogUpper_of_abs_le h_le

end

/-! ### Comparing two quantities by their exponents -/

/-! ### Sizes of the derived parameters -/

/-- `x¹¹ ≤ f ≤ exp P.constantBound * x¹¹ (log b)^{1/5}` for the number `f` of infinite places of
the number field `E = P.E D.towerExp` of the data. -/
instance hasLogBound_f :
    HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) := by
  rw [f, P.numInfPlaces_E]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- `D.M`, the product `p₀ p₁` of the two primes `D.levelPrime i`, lies between `b²⁰` and `b²²`. -/
instance instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB : HasLogBound D u D.M ((if u then 22 else 20) * D.logB) := by
  rw [M]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- `offWeight = a / x₁` has the exponent `log b - log x₁ + log x`. -/
instance instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX : HasLogBound D u D.offWeight (D.logB - D.logX₁ + D.logX) := by
  rw [cast_offWeight]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-! ### Inequalities and parities of the ranks -/

attribute [grind] t gap

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.ChosenPlaces
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chosen places, characters of given weight, finiteness of pairs and sizes of the different

Fix admissible data `D` (`New.Data`) with primes p₀, p₁ (p_i is `D.levelPrime i`) and an integer
`D.piMBar` of K of norm p₀p₁. The chosen places are the finite places of E that divide the complex
conjugate of `D.piMBar`.

The file defines residue characters at the chosen places, characters of U(1)(𝔸) of given weight and
pairs, and proves that there are finitely many pairs. It also bounds the generator of the different
of E and the root discriminant at the infinite places between `x ^ 10` and `x ^ 12`, where `log x`
is `D.logX`.

## Main definitions and results

* `New.Data.IsChosen`, `New.Data.ChosenPlace`: the chosen places, and those above p_i. Each lies
  above p₀ or p₁ (`New.Data.exists_levelPrime_mem_of_isChosen`). A place above p_i has norm p_i
  (`New.Data.q_eq_levelPrime`).
* `New.Data.chiMLocal`: residue characters of order q₂ at the chosen places, trivial elsewhere. At a
  chosen place it is the q₂-th power of a character `New.Data.chiMLocalRoot` of order q₂².
* `New.Data.chiZero`, `New.Data.chiM`: characters of U(1)(𝔸) of weight -w₀ and trivial tame part,
  and of weight 0 and tame part `New.Data.chiMLocal`. By
  `New.AutChar.exists_hasWeight_of_prod_eq_one` they exist because the formula of
  `New.AutChar.HasWeight` gives 1 on the integral rational points of U(1), which are q₁-th roots of
  unity (`New.Data.exists_char_hasWeight`).
* `New.Data.CriticalPair`: a character of weight -c with tame part trivial off the chosen places,
  and an integer z with 1 ≤ z ≤ t and z ≤ c ≤ 4b. There are finitely many
  (`New.Data.finite_criticalPair`).
* `New.Data.hasLogBound_deltaE`: at every infinite place the generator `New.Parameters.deltaE` of
  the different has absolute value in `[x ^ 10, x ^ 12]`.
* `New.Data.rootDisc_mem_Icc`, `New.Data.hasLogBound_rootDisc`: so does the root discriminant
  `New.Data.rootDisc`, their geometric mean. The class `D.HasLogBound u F l` says `|F| ≤ exp l` for
  `u = true` and `exp l ≤ F` for `u = false`; so `(if u then 12 else 10) * log x` gives both bounds
  at once.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁, a multiple of q₀ that
  depends on the exponent s = `D.towerExp` of the data; `New.Data.Φ` is the type of its infinite
  places.
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.Parameters.q₂`: The natural number q₂ = (q₀d)^(s+6); q₂² divides p_i - 1.
* `New.Data.liftWeight`: The number w_j(σ) = κ(σ) + (j + 1/2) Δ, with κ = `New.Data.weight`, the gap
  Δ = `New.Data.gap` and Δ/2 = `New.Data.halfGap`.
-/

noncomputable section

/-! ## Chosen places and characters of given weight -/

/-!
## Finiteness of pairs

The type `New.Data.CriticalPair` is finite. The input is the finiteness of the set of characters of
a given weight and tame part (`New.AutChar.finite_setOf_hasWeight`).
-/

/-! ## Bounds for the different and the root discriminant at infinity -/

namespace New.Data

open _root_.Real _root_.Polynomial _root_.Real.Polynomial _root_.NeZero _root_.GRHReadable.New.Parameters _root_.GRHReadable.Finset _root_.Finset

variable {P : Parameters} (D : Data P)

/-- At every infinite place `v : D.Φ` of the field `E` of exponent `s = D.towerExp`, the generator
`δ = P.deltaE s` of the different has `|δ|_v` in `[x ^ 10, x ^ 12]`, where `x = exp D.logX` is the
smallest of the three scales `x`, `x₁`, `b` of the data: the upper bound for `u = true`, the lower
bound for `u = false`. -/
instance hasLogBound_deltaE (v : D.Φ) (u : Bool) :
    D.HasLogBound u (v (P.deltaE D.towerExp)) ((if u then 12 else 10) * D.logX) := by
  -- The term `log A`, bounded by `P.constantBound`, is negligible against `log x`, while
  -- `towerDeg s` has size about `x ^ 11`.
  obtain ⟨A, hA, h_log, h_eq⟩ := exists_abs_log_le_and_apply_deltaE_eq v
  rw [h_eq, ← exp_log hA]
  -- Instance search bounds the product `exp (log A) * towerDeg s * √d` factor by factor. The
  -- sum of the exponents is compared with `10 log x` and `12 log x` by `h_log` and
  -- `D.scale_inequalities`.
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The root discriminant `rd_E = D.rootDisc` of the field `E = D.E` lies in `[x ^ 10, x ^ 12]`. -/
lemma rootDisc_mem_Icc : D.rootDisc ∈ Set.Icc (D.x ^ 10) (D.x ^ 12) := by
  have h_prod : D.rootDisc ^ D.f = ∏ v : D.Φ, v (P.deltaE D.towerExp) :=
    prod_deltaE_eq_rootDiscr_pow.symm
  have h_lower (v : D.Φ) : D.x ^ 10 ≤ v (P.deltaE D.towerExp) := by
    simpa [← exp_nat_mul] using D.hasLogLower_iff.1 (D.hasLogBound_deltaE v false)
  have h_upper (v : D.Φ) : v (P.deltaE D.towerExp) ≤ D.x ^ 12 := by
    simpa [← exp_nat_mul] using le_of_abs_le (D.hasLogUpper_iff.1 (D.hasLogBound_deltaE v true))
  -- Compare `f`-th powers, `f` the number of infinite places.
  constructor
  · refine le_of_pow_le_pow_left₀ (ne D.f) (rootDiscr_pos D.E).le ?_
    grw [h_prod, ← h_lower, prod_const, card_univ]
  · refine le_of_pow_le_pow_left₀ (ne D.f) (by positivity) ?_
    grw [h_prod, h_upper, prod_const, card_univ]

/-- The root discriminant of `E` has the upper exponent `12 log x` (`u = true`) and the lower
exponent `10 log x` (`u = false`), where `log x = D.logX`. -/
instance hasLogBound_rootDisc (u : Bool) :
    D.HasLogBound u D.rootDisc ((if u then 12 else 10) * D.logX) :=
  .of_mem_Icc (D.x ^ 10) (D.x ^ 12) D.rootDisc_mem_Icc (by cases u <;> simp)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weight bounds, the level N, and twists and m-fold twists for chains of lifts

The data `D` (`New.Data`) fix a CM field `E = D.E`, scales `x ≤ x₁ ≤ b`, a number `m` of lifts,
weights `κ` and `κ_j = D.liftWeight j` at the infinite places and a level `N`. The file bounds the
weight `κ` (`New.Data.weight`) and the numbers `κ_s` (`New.Data.shiftedWeight`,
`New.Data.liftWeight`). For a chain of lifts one takes powers `ϑ ^ j` of an m-fold twist `ϑ`, whose
powers of exponent `1, …, m` are all twists.

## Main definitions and results

* `New.Data.targetParameter`: the row parameter, a sequence of integers at each infinite place.
  `New.Data.targetParameter_eq` writes its later entries as `Δ / 2 - κ_j`.
* `New.Data.logLevelTarget`: the logarithm of the lower end of the range for the level, between
  `m log b` and `24 m log b`. `New.Data.log_N_mem_Icc_logLevelTarget` puts `log N` within `√(log b)`
  above it, so `log N` lies between `m log b` and `30 m log b`. `New.Data.N_modEq_one` gives `N ≡ 1`
  modulo `New.Data.cyclotomicConductor`.
* `New.Data.TameChar`, `New.Data.Twist`: characters of `U(1)(𝔸)` of weight `0` with tame part
  `tamePart` supported on a finite set `Q` of places; a twist has `tamePart w ≠ 1` on `Q`.
* `New.Data.untwistedLiftChar`, `New.Data.liftChar`: the characters `μ_j⁰` and `μ_j⁰ ϑ` of weight
  `-κ_j`.
* `New.Data.MFoldTwist`: twists whose powers of exponent `1, …, m` are twists
  (`New.Data.MFoldTwist.powTwist`).
* `New.Data.chainChar`: the character `μ_j⁰ ϑ ^ j` of lift `j` of a chain. It is given by
  `New.Data.liftChar` applied to `ϑ ^ j` and `j`.

Notions from other files:
* `New.Data.weight`: the weight `κ` of an infinite place of `E`. It is `b = a / x` at the
  `b`-places, which form a chosen finite set `D.bPlaces`, and `a / x₁` at the others; `a = x b`.
* `New.Data.shiftedWeight`, `New.Data.liftWeight`: `D.shiftedWeight i σ` is `κ_s = κ + (s + 1/2) Δ`
  at `s = i / 2`, and `D.liftWeight j σ` is `κ_j`; the gap is `Δ = D.gap = 2 * D.halfGap`.
* `New.Data.HasLogBound`: `D.HasLogBound u F l` is `|F| ≤ exp l` if `u` is true (`D.HasLogUpper`)
  and `exp l ≤ F` if `u` is false (`D.HasLogLower`).
* `New.AutChar`: the group of automorphic characters of `U(1)(𝔸)`.
* `New.AutChar.HasWeight`: `μ.HasWeight e ψ` says that the character `μ` has weight `e` and tame
  part `ψ`, that is, almost all residue characters `ψ_w` are trivial and
  `μ(u) = ∏_v u_v ^ e(v) * ∏_w ψ_w(u mod w)` whenever `u` has integral finite part.
-/

noncomputable section

/-! ## Bounds for the weights κ and κ_j -/

namespace New.Data

/-!
## The row parameter, the level N, twists and the characters of the lifts

`New.Data.le_of_hasLogBound` proves an inequality by comparing bounds `New.Data.HasLogBound`, so
sizes are recorded here as instances.
-/

section Level

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-- The size of `Ω = exp (γ - Re L'/L(1, χ_K)) * (2 π / rd_E)`: one has `x⁻¹³ ≤ Ω ≤ 1` (upper bound
for `u` true, lower for `u` false). Here `γ` is Euler's constant, `χ_K` is the quadratic character
of `K = ℚ(√-d)` for the prime `d = P.d`, and `rd_E` is the root discriminant of the field
`E = P.E s` of the data, where `s = D.towerExp` is the exponent with `2 ^ s = m ^ 22`. -/
instance instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX {u : Bool} : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  -- instance search finds `1 ≤ 2 π ≤ exp 6` and `x ^ 10 ≤ rd_E ≤ x ^ 12`; it remains to
  -- compare exponents, and the constants are small against `log x`
  have h_small : |chowlaSelbergConst P.d| + 6 ≤ D.logX := by
    grind [constantBound, Finset.sum_nonneg, D.scale_inequalities]
  unfold bigOmega
  exact .of_lower_of_upper (by grind)

/-! ### The size and the residue class of the level `N` -/

/-! ### Tame characters and twists -/

/-! ### The characters of the lifts -/

end Level

/-! ## Powers of tame characters and m-fold twists -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Embedding _root_.Function.Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) := by
  -- `w` lies above one of the two primes `p = D.levelPrime k`, and `D.piM * star D.piM` is `p`
  -- times a number prime to `p`.
  obtain ⟨k, -, hp_mem⟩ := (D.isChosen_iff (w := w)).1 hπ_mem
  obtain ⟨c, h_norm, h_coprime⟩ :
      ∃ c : ℕ, D.piM * star D.piM = D.levelPrime k * c ∧ (D.levelPrime k).Coprime c :=
    D.exists_piM_mul_star_eq_levelPrime_mul_coprime
  exact intValuation_eq_of_mul_star (levelPrime_modEq_one D k) hp_mem h_norm h_coprime hπ_mem

/-- At a chosen place `w` above the prime p_i = `D.levelPrime i`, the group GL_l over the residue
field at `w` has the same order as GL_l over the field with p_i elements. -/
lemma card_GL_resField_eq_card_GL_zmod (w : D.ChosenPlace i) (l : ℕ) :
    Nat.card (GL (Fin l) (ResField w.val)) = Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) := by
  -- The residue field has p_i elements, and p_i is prime, so it is isomorphic to
  -- `ZMod (D.levelPrime i)`.
  have : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.levelPrime i := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.q_eq_levelPrime w.property.right]
  have e : ZMod (D.levelPrime i) ≃+* ResField w.val :=
    ZMod.ringEquivOfPrime _ (D.levelPrime_prime i) h_card
  exact Nat.card_congr (Units.mapEquiv e.symm.mapMatrix.toMulEquiv).toEquiv

variable (D) in
/-- The product of the groups GL_l(𝔽_w) over the chosen places w above p₀ and p₁ has order
∏_i |GL_l(𝔽_{p_i})|^f, where p_i = `D.levelPrime i` and f is the number of infinite places of E:
there are f chosen places above each p_i. -/
lemma card_pi_GL_chosenPlace (l : ℕ) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x))) =
      ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f :=
  calc Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x)))
      = ∏ i : Fin 2, ∏ w : D.ChosenPlace i, Nat.card (GL (Fin l) (ResField w.val)) :=
        Nat.card_pi.trans (Fintype.prod_sigma _)
    _ = ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f := by
        simp only [card_GL_resField_eq_card_GL_zmod, prod_const, card_univ, card_chosenPlace]

/-! ### The principal level and the orders of stabilisers -/

/-! ### The residue characters, and size bounds -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Weights
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, weights and lift diagrams of the definite spaces

A weight is given by its last entry and by the number of columns of each height of its Young diagram
at each infinite place of `E`. This file fixes the weights on the spaces `X_j` and `Y_m`. It defines
the Harish-Chandra parameters of the `X_j` and of `Y_m` in decreasing order, the highest weights
`μ(X_j)` and `μ(Y_m)`, and the diagrams of the lifts between the `X_j`. It computes the columns and
bounds the rows of these diagrams, and it shows that `μ(X_m)` and `μ(Y_m)` interlace. It also
computes `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|·|` is the sum of the entries.

## Main definitions and results

* `New.Data.columnCount`, `New.Data.lastEntry`: the columns and the last entry of the weight on
  `X_j`.
* `New.Data.keptColumns`, `New.Data.columnsY`: the columns of the weight on `Y_m`, obtained by
  branching.
* `New.Data.paramX`, `New.Data.weightX`, `New.Data.liftDiagram`: the doubled parameters and the
  weights of the `X_j`, and the diagrams of the lifts.
* `New.Data.weightX_eq`, `New.Data.weightY_eq`: the weights in terms of their columns.
* `New.Data.branchExponent_eq`: the formula for `n_τ`.

Notions from other files:
* `New.Data`: data `D` for parameters `P : New.Parameters`. They give a CM field `E`, the number
  `m = D.m` of lifts and a rank `r = D.r`. From these come `k = D.k = r + 1 - m`, `t = D.t = 5 r`,
  the ranks `n_j = D.n j = k + j (t + 1)` and the gap `Δ = D.gap = 2 * D.halfGap = 2 r ^ 8`.
* `X_j`, `Y_m`: the standard definite hermitian spaces over `E` of ranks `n_j` and `n_m - 1`. Lift
  `j + 1` is the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Branching is the
  restriction of representations from `U(X_m)` to `U(Y_m)`. This file has only their weights.
* `New.Data.Φ`: the set of infinite places of `E`.
* `New.Data.a`, `New.Data.aPlaces`: the integer `a = x b`, for the scales `x` and `b` of the data,
  and the set of `a`-places, the places `≡ 1` modulo `P.q₀`.
* `New.Data.liftWeight`: the weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at `σ`, with `κ = D.weight`. It is
  not to be confused with the column count `New.Data.columnCount`.
* `New.Data.targetParameter`: the sequence `λ^Y = (k/2 - 1, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at a
  place, where `κ_{i - 1/2} = κ_i - Δ / 2`.
-/

noncomputable section

/-! ## The column diagrams of the weights -/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- Let `m = D.m` be the number of lifts, and let `X_m`, `Y_m` be the definite spaces of ranks `n_m`
and `n_m - 1`. For `h < n_m` this is the number of columns of height `h` of the weight on `X_m` that
keep their height under branching to `Y_m` (see `weightY_eq`). It is `Δ / 2 − (t + 1) / 2`, with
`Δ / 2 = D.halfGap` half the gap, if `h ≥ k` and `h ≡ k` mod `t + 1`, and `0` otherwise. -/
def keptColumns (h : ℕ) : ℕ := if D.k ≤ h ∧ D.t + 1 ∣ h - D.k then D.reducedHalfGap else 0

/-- The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see
`weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on
`X_m` that are not kept. -/
def columnsY (τ : D.Φ) (h : ℕ) : ℕ :=
  D.keptColumns h + (D.columnCount τ (h + 1) - D.keptColumns (h + 1))

end New.Data

/-!
## Parameters, weights and lift diagrams of the definite spaces

Parameters are doubled, so that they are integers; weights are not doubled. Entries and rows are
numbered from `0`.
-/

section Diagrams

open _root_.GRHReadable.Finset _root_.Finset

namespace New

namespace Data

variable {P : Parameters} (D : Data P)

/-! ### The parameters and weights of the spaces `X_j` -/

/-! ### The columns and rows of the diagrams -/

/-! ### The parameter and the weight of `Y_m` -/

/-- The first `k - 1` entries of the sequence `λ^Y = D.targetParameter τ` form the block
`[k - 1] = (k / 2 - 1, …, 1 - k / 2)`, where `k = D.k` is the (even) rank of `X_0`; both sides are
doubled. -/
lemma two_mul_targetParameter_of_lt (τ : D.Φ) {p : ℕ} (hp : p + 1 < D.k) :
    2 * D.targetParameter τ p = twiceBlockEntry (D.k - 1) p := by
  obtain ⟨v, hv⟩ : Even D.k := D.k_even
  rw [targetParameter, ite_eq_left hp, twiceBlockEntry]
  omega

/-- The entry `k - 1 + i` (with `k = D.k`) of the parameter `λ^Y = D.targetParameter τ` is
`-κ_{i + 1/2} = Δ / 2 - κ_{i+1}`, where `Δ / 2 = D.halfGap` and
`κ_{i+1} = D.liftWeight (i + 1) τ`. -/
lemma targetParameter_k_sub_one_add (τ : D.Φ) (i : ℕ) :
    D.targetParameter τ (D.k - 1 + i) = D.halfGap - D.liftWeight (i + 1) τ := by
  have hk : 0 < D.k := D.k_pos
  rw [targetParameter_eq, ite_eq_right (by omega), show D.k - 1 + i + 2 - D.k = i + 1 by omega]

/-- The block `[n_m - 1]` is `[n_m]` without its first entry, raised by `1 / 2`; both sides are
doubled. Here `[n] = ((n - 1) / 2, …, (1 - n) / 2)` and `n_m = D.n D.m` is the rank of `X_m`. -/
lemma twiceBlockEntry_n_sub_one (p : ℕ) :
    twiceBlockEntry (D.n D.m - 1) p = twiceBlockEntry (D.n D.m) (p + 1) + 1 := by
  grind [twiceBlockEntry, D.n_pos D.m]

/-- The columns of height `u` that keep their height under branching are at most as many as all
columns of height `u` at `τ`. With `μ = μ(X_m)`, `μ' = μ(Y_m)` and `u = p + 1 < n_m` this is
`μ'_p - μ_{p+1} ≤ μ_p - μ_{p+1}`. Together with `μ_{p+1} ≤ μ'_p` (`weightY_eq_weightX_add`) it says
that the weights interlace. -/
lemma keptColumns_le_columnCount (τ : D.Φ) (u : ℕ) : D.keptColumns u ≤ D.columnCount τ u := by
  have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_weight : D.liftWeight 1 τ = D.liftWeight 0 τ + 2 * D.halfGap := D.liftWeight_succ 0 τ
  grind [keptColumns, columnCount, reducedHalfGap, Data.gap, D.one_lt_k]

/-- No column of height `u < k` keeps its height under branching, where `k = D.k` is the rank of
`X_0`. -/
lemma keptColumns_eq_zero_of_lt_k {u : ℕ} (hu : u < D.k) : D.keptColumns u = 0 :=
  ite_eq_right fun h_block ↦ hu.not_ge h_block.1

/-- With `m = D.m` and `n_m = D.n D.m`, `D.keptColumns (n_m - 1) = 0`: no column of height `n_m - 1`
of the weight on `X_m` keeps its height under branching to `Y_m`. Hence the weights `μ(X_m)` and
`μ(Y_m)` have the same last entry. -/
lemma keptColumns_n_sub_one : D.keptColumns (D.n D.m - 1) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, D.m = l + 1 :=
    Nat.exists_eq_add_one.2 (by linarith [D.ten_thousand_le_m])
  obtain ⟨s, hs⟩ : Odd D.t := D.t_odd
  have h_rank : D.n (l + 1) = D.n l + (D.t + 1) := D.n_succ l
  have h_between : D.n D.m - 1 ∈ Ioo (D.n l) (D.n (l + 1)) := by
    rw [hl, mem_Ioo]
    omega
  exact ite_eq_right fun h_block ↦ D.not_dvd_sub_k l h_between h_block.2

/-- For `u ≤ N`, the sum of `D.columnsY τ v` over heights `u ≤ v < N`, plus `D.keptColumns N`,
equals the sum of `D.columnCount τ v` over `u < v ≤ N`, plus `D.keptColumns u`. The `keptColumns`
terms telescope. -/
lemma sum_columnsY_add_keptColumns (τ : D.Φ) {u N : ℕ} (hN : u ≤ N) :
    ∑ v ∈ Ico u N, D.columnsY τ v + D.keptColumns N =
      ∑ v ∈ Ico (u + 1) (N + 1), D.columnCount τ v + D.keptColumns u := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top (Nat.add_le_add_right hN 1), columnsY]
    grind [D.keptColumns_le_columnCount τ (N + 1)]

/-- At most `Δ / 2 = D.halfGap` columns of each height keep their height under branching. -/
lemma keptColumns_le_halfGap (u : ℕ) : D.keptColumns u ≤ D.halfGap := by
  grind [keptColumns, reducedHalfGap]

/-- At most `Δ / 2 = D.halfGap` columns of each height `u > k` lose a box under branching. -/
lemma columnCount_sub_keptColumns_le_halfGap (τ : D.Φ) {u : ℕ} (hu : D.k < u) :
    D.columnCount τ u - D.keptColumns u ≤ D.halfGap := by
  grind [keptColumns, columnCount, reducedHalfGap, Data.gap, D.one_lt_k]

/-- The weight `μ(Y_m)` at `τ` has at most `Δ = D.gap` columns of each height `u ≥ k`. -/
lemma columnsY_le (τ : D.Φ) {u : ℕ} (hu : D.k ≤ u) : D.columnsY τ u ≤ D.gap := by
  rw [columnsY, Data.gap, two_mul]
  exact add_le_add (D.keptColumns_le_halfGap u)
    (D.columnCount_sub_keptColumns_le_halfGap τ (Nat.lt_succ_of_le hu))

/-! ### The exponent of the branching map -/

end Data

end New

end Diagrams

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

section ColumnDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-! ### The primes dividing `π` -/

/-! ### The level of stage `j` -/

/-- A chosen bijection between the finite index sets Y_m and `InitIndex m`, which have the same
cardinality. -/
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  Fintype.equivOfCardEq <| by
    simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
    grind [ϱ, n]

lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 :=
  (card_congr D.lastIndexEquiv).trans (Fintype.card_fin _)

/-- The weight on `Y_m` has `D.columnsY τ u` columns of height `u` at the infinite place `τ`. There
is a number `l` that bounds the boxes in the columns of height at least `k` and less than
`n_m - 1`, summed over `τ`, and satisfies `((l ^ l) ^ 3) ^ 2 ≤ exp (x ^ 70)`, with `x = D.x` the
length of the prime sum. -/
lemma exists_sum_columnsY_le_and_pow_le_exp :
    ∃ l : ℕ, (∑ τ : D.Φ, ∑ u ∈ Ico D.k (card (D.Y D.m)), u * D.columnsY τ u ≤ l) ∧
      (((l : ℝ) ^ l) ^ 3) ^ 2 ≤ Real.exp (D.x ^ 70) := by
  -- Take `l = f n_m² Δ`, with `Δ = D.gap`.
  refine ⟨∑ _ : D.Φ, D.n D.m * (D.n D.m * D.gap), sum_le_sum fun τ _ ↦ ?_, ?_⟩
  · -- at most `n_m` heights, each below `n_m`, and at most `Δ` columns of each height
    rw [card_Y_m]
    refine (sum_le_card_nsmul _ _ (D.n D.m * D.gap) fun u hu ↦ ?_).trans ?_
    · exact Nat.mul_le_mul (by grind) (D.columnsY_le τ (mem_Ico.1 hu).1)
    · exact Nat.mul_le_mul_right _ (by grind [Nat.card_Ico])
  · refine Real.le_exp_of_log_le ?_
    push_cast [sum_const, card_univ, smul_eq_mul, Real.log_pow]
    exact D.le_of_hasLogBound

/-! ### Source forms and smooth forms -/

/-! ### Restriction of forms from `X_m` to `Y_m` -/

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group on Y_m to that on X_m,
relabelling along `New.Data.lastIndexEquiv`. -/
def borderU :
    U (1 : Matrix (D.Y D.m) (D.Y D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (Equiv.refl Unit))).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f D.E))))

end New.Data

end ColumnDefs

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Rows
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spaces Y_j and W_j, the forms on them, and the target parameter

This file treats the hermitian spaces Y_j and W_j and the forms on them, for admissible data
`New.Data` and a tame character ϑ with modulus Q. The chosen places are the prime divisors of
`New.Data.piM`, written π̄₀π̄₁ as one symbol, with conjugate `New.Data.piMBar` written π₀π₁. These
are one half of the places above M = p₀p₁, and N = ππ̄ is the level. The target parameter ς
(`New.Data.targetParameter`) is a staircase whose lower steps are at least the gap h = 2h₂ apart, so
the spaces of forms `New.Data.principalForms` are finite-dimensional. This file also sets up the
levels and Weil representation data along the spaces Y_j, the gaps of the target parameter, and the
Harish-Chandra parameters on the descent pairs (W_j, V_j).

## Main definitions and results

* `New.Data.spaceY`: the spaces Y_j with their lattices; `New.Data.spaceW`: the diagonal spaces W_j.
* `New.Data.goodForms`: the image of the idempotent e₀ on forms of principal level at the chosen
  places.
* `New.Data.isCuspKernel_typeKernel_paramW`: for signs such that entries of ς at indices of opposite
  sign differ by at least h, the kernel of this parameter (`New.Data.paramW` = 2ς) is a cusp kernel
  of order h₂.
* `New.Data.paramsCorrespond_descentPair`, `New.Data.fitsParams_descentPair`: the parameters on W_j
  and V_j correspond, by insertion of the block of the centre −w_j, and the descent pair (W_j, V_j)
  satisfies `New.DescentPair.FitsParams`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.Data.liftWeight`: the weight w_j = κ(σ) + j·h + h₂ at the infinite place σ, with
  κ = `New.Data.weight`, h the gap and h₂ half the gap.
-/

noncomputable section

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

section ChainData

open _root_.GRHReadable.New.stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The inclusion of the basis index set of Y_j in that of Y_{j+1} as the first summand. -/
abbrev inclY : D.Y j ↪ D.Y (j + 1) := Function.Embedding.inl

/-- The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level
place: the chosen places and the places of the modulus Q of ϑ. -/
abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

/-- The group ∏_w GL(Y_j mod w) of families of invertible matrices indexed by the basis of Y_j, one
over the residue field of each level place w: the chosen places (the left summand of the index set)
and the places of the modulus Q of ϑ (the right summand). The reductions of an integral point of
U(Y_j) at the level places form such a family. -/
abbrev LevelReductionsY : Type :=
  ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    GL (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x))

/-- The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
residue fields. -/
abbrev chainTamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.liftTamePart (TameChar.pow ϑ (j + 1)) (j + 1)

end ChainData

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.GRHReadable.New.Exchange

attribute [-grind] m_even

end Parameters

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.TestedForms
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Point forms, Hecke adjoints and false lifts on the definite space of a descent pair

This file studies algebraic forms on the definite space `V = I_n` of a descent pair `O`
(`New.DescentPair`). The pair gives a space `W` of rank `r`, an embedding `O.incl` of `r` into `n`,
and places indexed by `O.ChosenIndex` (the set M of chosen places) and `O.TwistIndex` (the set Q of
the twist). For each `σ ∈ Aut ℂ`, `New.LevelPlaces.LevelForm.innerAt σ` is `σ⁻¹` of the inner
product of the `σ`-conjugates of two forms. Point forms, supported on one class, have explicit inner
products and descents, and the Hecke polynomial `H_w(X)` at a split place has an explicit adjoint
for these pairings. Let `Z` (in use, the space of lifts) lie in the image of a central idempotent
`e₀` and be killed by `H_w(X_*)`, where `X_* = O.liftHeckeRoot w`. On forms orthogonal to the false
lifts, the orthogonal projection (for `σ = 1`) to `Z` does not increase the norm at any `σ`.

## Main definitions and results

* `New.Rows.IsPointLift`, `New.Rows.exists_isPointLift`, `New.Rows.pointLift`: an element `A` of the
  integral level with prescribed columns at `O.ChosenIndex` and rows at `O.TwistIndex`.
* `New.Rows.pointForm`: the point form at `h A`; `New.Rows.inner_pointForm` and
  `New.Rows.normalizedDescent_pointForm` compute its inner products and its descent
  `New.DescentPair.normalizedDescent`, whose finite datum is `New.Rows.pointFormDatum`.
* `New.LevelPlaces.LevelForm.innerAt_heckePolyOnForms` computes the adjoint of `H_w(X)` for the
  pairing `innerAt σ`.
* `New.DescentPair.falseLiftsAt`, `New.DescentPair.IsOrthogonalToFalseLifts`,
  `New.DescentPair.IsTestForm`: false lifts, the forms orthogonal to them, and the integral ones
  among these for a fixed `e₀` and `Z = ker O.normalizedDescent`.
* `New.Selmer.DenominatorLe`: a bound on the ℓ-adic denominator of the projection to a subspace Z.
* `New.DescentPair.normSqAt_starProjection_le`: on forms orthogonal to the false lifts the
  projection to Z does not increase the norm at σ.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of the index set r into the larger index set n, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on V = I_n with the weight, level and character of
  the pair; the level sits at two finite sets of split places, M and Q.
* `New.DescentPair.heckePolyOnForms`: the operator H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i} on
  forms, for a split place w that, with its conjugate, is off M and Q;
  `New.DescentPair.liftHeckeRoot` w is the value X_* at which it is taken.
* `New.DescentPair.normalizedDescent`: the descent, a linear map from forms Ξ on V to functions on
  U(W)(𝔸): its value at g is the class sum over h, for `New.DescentPair.levelGroup`, of
  `New.DescentPair.conjKernel` at g and h applied to Ξ(h). It is adjoint to the lift from W
  (`New.DescentPair.inner_thetaLift`).
* `New.LevelPlaces.placeAt`: the chosen places and the places of Q as one family, indexed by
  `O.ChosenIndex ⊕ O.TwistIndex`.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and `New.OneLift.LiftVolumeHeight` for related
work.
-/

/-!
## Point forms with prescribed finite datum: inner products and descent

Moving the point by an element `A` of the integral level changes the block datum `Ψ(T)` of the
descent to `Ψ(A⁻¹ T)`.
-/

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] {O : DescentPair E r n}

variable (O) in
/-- The map sending `v` to the form `δ_h (v)` on `V = I_n` (`New.deltaForm`), supported on the class
of the point `h` of the finite unitary group `Gf E n`: its value at `y` is the sum of
`O.levelChar (h⁻¹ γ y) • ρ γ⁻¹ v` over the rational `γ` (embedded by `embFin`) with `h⁻¹ γ y` in the
level group of `O`. Here `ρ` is the representation whose highest weight is given by `O.columnCount`
and the determinant exponents `O.detExp`, and `WeylIndex n O.columnCount` indexes the coordinates of
its vectors. -/
noncomputable def classForm (h : Gf E n) : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar h

end New.Rows

/-! ## The adjoint of the Hecke polynomial at a split place -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Twist.FitTwists
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ratio of twisted to untwisted Hecke L-values, main pairs and regular families of twists

Consider a pair `(ν, z)`, a tame character `ϑ` with set of places `Q` and a sign `s = ±1` (by
default `1`). For these, `New.Data.CriticalPair.ratio` is the quotient
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. The remaining definitions record what the
congruence arguments need to know about a family of twists `θ ι`. The family has one twist for each
prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ` (`New.PrimePadicIso`).

## Main definitions

* `New.Data.goodLift`: the lift `New.Data.singleLift` restricted to good forms, whose range is the
  space of lifts.
* `New.Data.CriticalPair.IsRamified`, `New.Data.CriticalPair.IsMainPair`: ramified pairs and main
  pairs.
* `New.Data.denominatorBudget`: the bound for the sums over primes of the logarithmic denominator
  bounds.
* `New.Data.IsNegligible`: numbers `e ℓ ≥ 0` with `∑ e ℓ log ℓ ≤ x ^ C` over every finite set of
  primes.
* `New.Data.HasSmallRatios`: families of twists `θ ι` with modulus prime to `ℓ` whose powers have
  ratios of L-values of small height.
* `New.Data.IsRegularFamily`: regular families, that is, families with small ratios for whose powers
  the projections to the lifts have small denominators.

Notions from other files:
* `New.AutChar.L`: The partial Hecke L-function of the character x ↦ ν(x/x̄) of E.
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ `D.t` and a character ν of U(1)(𝔸) of weight −c, with
  z ≤ c(v) ≤ 4 `D.b` at every infinite place v and tame part ψ supported on the chosen places.
* `New.Data.Twist`, `New.Data.MFoldTwist`: A tame character whose tame part ψ_w (for an m-fold
  twist: each ψ_wⁿ, 1 ≤ n ≤ m) is non-trivial at every place w of its finite set Q.
* `New.HeightLe`: A bound for the height of a family of complex numbers indexed by the ι.

## Relation to the literature

See `New.Congruences.FitTwistsExist` for related work.
-/

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`New.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- The trivial twist has the trivial character of `U(1)(𝔸)`. -/
lemma Twist.toAutChar_one : (1 : D.Twist).toAutChar = 1 :=
  rfl

/-- The modulus `Q` of the trivial twist, its finite set of finite places, is empty. -/
lemma Twist.Q_one : (1 : D.Twist).Q = ∅ :=
  rfl

end LValueRatio

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-- Let `D` be admissible data and `ϖ = D.piM` the integer of E whose prime divisors are the
chosen places. The ideal generated by `ϖ` is the product of the primes `D.chosenPlace i`, over all
pairs `i = (k, w)` with `w` a chosen place above the prime `p_k = D.levelPrime k`. -/
lemma New.Rows.span_piM {P : Parameters} (D : Data P) :
    Ideal.span {D.piM} = ∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal := by
  -- Both sides consist of the `x` that lie in every prime `D.chosenPlace i`. For the left side pass
  -- to the integral adeles, where `D.piM` vanishes to order one at each place containing it.
  have h_places (w : FinPlace D.E) : D.piM ∈ w.asIdeal ↔ w ∈ Set.range D.chosenPlace := by
    simp [D.range_chosenPlace, Data.IsChosen]
  ext x
  rw [Ideal.mem_span_singleton, ← dvd_iff_Ô D.piM_ne_zero,
    dvd_iff_reduceAt_eq_zero D.intValuation_piM,
    mem_prod_finPlace_iff D.isConjApart_chosenPlace.injective]
  simp only [h_places, Set.forall_mem_range]
  -- The image of `x` reduces to `0` at a place exactly if the place contains `x`.
  exact forall_congr' fun i ↦ by simp

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.WeilData _root_.NumberField

variable {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n'] [DecidableEq n']

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `η` (rows
`l`) stacked over the matrix of variables `X (τ, a, b)` (rows `n'`), both with columns `n`. -/
def stackedDet (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n) : MvPolynomial (Φ × n' × n) ℂ :=
  (((η.map C).fromRows (of fun (a : n') (b : n) ↦ X (τ, a, b))).submatrix id j).det

variable (E : Type) [Field E] [CMType E] [WeilData E] (m : ℕ)

/-- The modulus of E whose ideal is the whole ring of integers. -/
abbrev unitModulus (E : Type) [Field E] [NumberField E] [IsCMField E] : Modulus E where
  ideal := ⊤
  ne_bot := top_ne_bot
  not_le_star w := by simp [w.isPrime.ne_top']

variable {E}

/-- The function `𝖺(h) c(det h)` on the finite adelic points of `U(I_{n'})`: the class sum over
`U(I_m)` at the level `New.stdLevel` of the theta kernel with characters `c` and `1`, trivial
modulus, constant finite datum and polynomial `1`, taken at archimedean component `1` on both
groups. The coefficient `𝖺(h)` is the value for `c = 1`. -/
def carrierCoeff (c : AutChar E) (h : Gf E n') : ℂ :=
  stdClassSum (stdLevel E (Fin m))
    (modKernelStdSpace (n' := n') (stdSpace E (Fin m)) c 1 (unitModulus E) 1 1 ⟨1, ·⟩ h)

end New.Rows

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Sum _root_.GRHReadable.New.LevelPlaces _root_.NumberField

variable {P : Parameters} (D : Data P)

/-! ### Index sets and the numbering of the basis -/

/-! ### Choices of classes and rows -/

/-- A chosen invertible matrix over E whose rows lie in the lattice at the class `i.1` and whose
entries are small at every complex embedding (`New.Space.exists_short_basis_stdSpace`). -/
def shortRows (i : D.RowChoice) : Matrix D.FlatIndex D.FlatIndex (P.E D.towerExp) :=
  (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.1.out).choose.valᵀ

variable {D} (ϑ : D.TameChar) (j : D.LiftIndex)

/-! ### Characters, padding, the polynomial and the functions `𝖥_i` -/

/-- The character χ′ = χ^j·ϑ of [U(1)], for the fixed weight-zero character χ of tame part ω and
a tame character ϑ. -/
def twistedChiMPow : AutChar D.E := D.chiM ^ j.val * ϑ.toAutChar

/-- The character `twistedChiMPow ϑ j = D.chiM ^ j * ϑ` has weight `0` at every infinite place. Its
tame part is `D.liftTamePart ϑ j = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` is the tame
part of `D.chiM`. -/
lemma twistedChiMPow_hasWeight : (twistedChiMPow ϑ j).HasWeight 0 (D.liftTamePart ϑ j) := by
  simpa [twistedChiMPow, liftTamePart] using (D.chiM_hasWeight.zpow j).mul ϑ.hasWeight

/-- The natural number j + ⌊(t + k − 1)/2⌋, the exponent of υ in `New.Data.firstFactorChar`. -/
abbrev firstFactorCharExp : ℕ := j + (D.t + D.k - 1) / 2

/-- The character ν″ = μ_j⁰ϑ·υ^{j + ⌊(t+k−1)/2⌋} of [U(1)], with μ_j⁰ϑ = `New.Data.liftChar` the
character of the j-th lift. -/
abbrev firstFactorChar : AutChar D.E := D.liftChar ϑ j * upsilonU1 ^ firstFactorCharExp j

end New.Data

/-! ## Determinant count and character exponent at each infinite place -/

namespace New.Data

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`New.Data.signsW` and whose doubled parameter is `New.Data.paramW`; here `1 ≤ j ≤ m`.
-/

section SeparationWeights

open _root_.Fintype _root_.Int

variable {P : Parameters} (D : Data P)

variable {D} (j : D.LiftIndex) (τ : D.Φ)

variable (D) in
/-- Six times the rank `r` of `W_j` is at most the largest rank `n_m = D.n m`. -/
lemma six_mul_r_le_n : 6 * D.r ≤ D.n D.m := D.nat_le_of_hasLogBound

variable (D) in
/-- The rank `k` of the source exceeds `100 m + 9`. -/
lemma hundred_mul_m_add_nine_lt_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound

variable (D) in
/-- The number `t = D.t` is five times the rank `r` of `W_j`. -/
lemma t_eq_five_mul_r : D.t = 5 * D.r := rfl

/-- The index set of `V″` has `r + 9 m + 1` elements: `r` for `W_j`, `3 m` for the padding and
`6 m + 1` for `W♭`. -/
lemma card_firstFactorIndex : card (FirstFactorIndex j) = D.r + 9 * D.m + 1 := by
  grind [card_sum, card_rowIndex, card_fin, j.2.2]

end SeparationWeights

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- The powers of `ϖ = D.piM` are not zero. -/
instance fact_piM_pow_ne_zero (c : ℕ) : Fact (D.piM ^ c ≠ 0) := ⟨by simp⟩

end TwistTameness

end New.Data

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.DeterminantProducts
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of determinants and first-column coordinates under substitution

This file studies polynomials in the entries of variable matrices `x_τ`, one for each `τ : Φ`, with
rows indexed by `N` and columns by `L`. It studies how these polynomials transform under the
two-sided linear substitutions `New.Rows.twoSidedSubst`, `x_τ ↦ c_τᵀ x_τ g_τᵀ`. It treats products
of determinants of constant matrices stacked over `x_τ`. It also treats the coordinates of a
polynomial in its first `p` columns, where `p` is a number of columns.

## Main definitions and results

* `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd`: a product of determinants of
  constant matrices stacked over `x_τ` (`New.Rows.stackedDet`). The substitution sends the product
  for the matrices `M τ k * (g τ)ᵀ` to a scalar multiple of the product for the matrices `M τ k`.
* `New.Rows.firstColsCoord`, `New.Rows.twoSidedSubst_firstColsCoord`: the coordinates of a
  polynomial in its first `p` columns; if the substitution with column matrices
  `fromBlocks 1 0 0 (g τ)` (fixing the first `p` columns) sends `F'` to a multiple of `F`, the
  coordinates of `F'` and `F` are related by the Schur matrix (`New.schur`).

Notions from other files:
* `New.nablaBasis`, `New.schur`: products of minors indexed by families of standard fillings
  (`New.WeylIndexFamily`), and the matrix of a substitution of rows in these polynomials.
-/

noncomputable section

section StackedDeterminants

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

variable {Φ a L N : Type} [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N] [Fintype L]
  [DecidableEq L]

namespace New.Rows

/-- The substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the entries of `N × L`
matrices `x_τ`. -/
abbrev twoSidedSubst (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) :
    MvPolynomial (Φ × N × L) ℂ →ₐ[ℂ] MvPolynomial (Φ × N × L) ℂ :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × L) ↦
    ∑ i : N, ∑ j : L, (c τ i a * g τ b j) • X (R := ℂ) (τ, i, j)

/-- Rewrites a polynomial in matrix entries `x_{τ,i,j}` as a polynomial in the first `p` columns,
with coefficients polynomials in the entries of the columns indexed by `L`. -/
def inFirstCols {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ →ₐ[ℂ]
      MatrixPoly ((_ : Φ) × N) (MvPolynomial (Φ × N × L) ℂ) :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × (Fin p ⊕ L)) ↦
    Sum.elim (fun i : Fin p ↦ X ⟨⟨τ, a⟩, i.val⟩) (fun l : L ↦ C (X (τ, a, l))) b

/-- The product over `τ` and `k` of the determinants of `M τ k` stacked over the variable matrix
`x_τ` (`New.Rows.stackedDet`), columns ordered by `e`. -/
def stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
    (M : (τ : Φ) → ι τ → Matrix a L ℂ) : MvPolynomial (Φ × N × L) ℂ :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDet τ (M τ k) e

/-- Write `det (A; x_τ)` for the determinant of a constant matrix `A` stacked over the variable
matrix `x_τ`; `stackedDetProd` is a product of these. Substituting `x_τ ↦ c_τᵀ x_τ g_τᵀ` in the
product of the `det (M τ k * g_τᵀ; x_τ)` gives the product of the `det (M τ k; x_τ)`, each factor
at `τ` multiplied by `det c_τ * det g_τ`. -/
lemma twoSidedSubst_stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type}
    [∀ τ : Φ, Fintype (ι τ)] (M : (τ : Φ) → ι τ → Matrix a L ℂ) (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) :
    twoSidedSubst c g (stackedDetProd e fun (τ : Φ) (k : ι τ) ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  -- It suffices to treat one factor. If `A` is its matrix on the right, the matrix on the left is
  -- `diag(1, c)ᵀ · A · gᵀ`.
  have h_factor (τ : Φ) (B : Matrix a L ℂ) :
      twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
        ((c τ).det * (g τ).det) • stackedDet τ B e := by
    let A : Matrix (a ⊕ N) (a ⊕ N) (MvPolynomial (Φ × N × L) ℂ) :=
      ((B.map C).fromRows (of fun i j ↦ X (τ, i, j))).submatrix id e
    have h_left : twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
        (C.mapMatrix (fromBlocks 1 0 0 (c τ))ᵀ * (A * C.mapMatrix ((g τ).submatrix e e)ᵀ)).det := by
      rw [stackedDet, AlgHom.map_det]
      congr 1
      ext (i | i) j : 2
      · simp [A, mul_apply, one_apply, ← e.sum_comp]
      · simp [A, mul_apply, mul_sum, mul_add, mul_assoc, mul_comm, ← e.sum_comp, ← C_mul']
    simp only [h_left, det_mul, ← RingHom.map_det]
    simp [stackedDet, A, ← C_mul', mul_comm, mul_left_comm, mul_assoc]
  simp only [stackedDetProd, map_prod, h_factor, prod_smul, prod_const, card_univ]

/-- The coordinate `l` of `F` in the first `p` columns: regard `F` as a polynomial in these
columns (`New.Rows.inFirstCols`), pair it with the basis polynomial `l` of weight `κ` (a product of
minors, `nablaBasis`) by the form `⟨P, Q⟩ = P(∂) Q (0)` (`fockPairing`) and divide by the hook
number. This is the integer `⟨f, f⟩` for the product `f` of the leading principal minors with
exponents `κ`, at the ranks `rankAt (fun _ ↦ N) τ = card N`. The result is a polynomial in the
entries of the columns `L`. If `F` is the polynomial (`toPoly`) of a vector `ζ (z)` of the Weyl
module of weight `κ`, with `z` the columns `L`, these are the coordinates of `ζ (z)`. -/
def firstColsCoord {p : ℕ} [Fintype Φ] (κ : Φ → ℕ → ℕ) (F : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ)
    (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) : MvPolynomial (Φ × N × L) ℂ :=
  (hookNumber κ (rankAt fun _ : Φ ↦ N) : ℂ)⁻¹ •
    fockPairing (MvPolynomial (Φ × N × L) ℂ) (inFirstCols F)
      (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l)

omit [DecidableEq L] in
/-- Let `F`, `F'` be polynomials in the entries of matrices `x_τ` with columns `Fin p ⊕ L`, and
suppose that the substitution `x_τ ↦ c_τᵀ x_τ diag(1, g_τ)ᵀ` (`twoSidedSubst`) sends `F'` to
`s • F`. Let `b_l` be the products of minors of weight `κ` in the first `p` columns (`nablaBasis`),
indexed by families `l` of standard fillings. The coordinate `firstColsCoord κ F l` is the Fock
pairing of `F` with `b_l` in these columns, divided by the hook number; it is a polynomial in the
entries `z_τ` of the columns `L`. The Schur matrix is given by
`b_l (c y) = ∑ l', schur κ c l l' * b_l' (y)`. Then the combination of the coordinates of `F'` by
its row `l` goes to `s` times the coordinate `l` of `F` under `z_τ ↦ c_τᵀ z_τ g_τᵀ`. -/
lemma twoSidedSubst_firstColsCoord {p : ℕ} [Fintype Φ] (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) [DecidableEq Φ] {F F' : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ}
    {s : ℂ} (h_subst : twoSidedSubst c (fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) F' = s • F)
    (κ : Φ → ℕ → ℕ) (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    twoSidedSubst c g
        (∑ l' : WeylIndexFamily (fun _ : Φ ↦ N) κ, schur κ c l l' • firstColsCoord κ F' l') =
      s • firstColsCoord κ F l := by
  -- Take coordinates in `h_subst`. Under `inFirstCols` the substitution by `(c, diag(1, g))` splits
  -- into `twoSidedSubst c g` on the coefficients and `rowSubst cᵀ` on the first columns; the
  -- adjoint of the latter is `rowSubst c` (`fockPairing_rowSubst`), which acts on the basis by the
  -- Schur matrix (`sum_schur_smul_nablaBasis`).
  let R : Type := MvPolynomial (Φ × N × L) ℂ
  let φ : R →+* R := twoSidedSubst c g
  have h_split : (inFirstCols (p := p)).comp (twoSidedSubst c fun τ ↦ fromBlocks 1 0 0 (g τ)) =
      ((rowSubst fun τ ↦ ((c τ).map C)ᵀ).restrictScalars ℂ).comp
        ((mapAlgHom (twoSidedSubst c g)).comp inFirstCols) :=
    algHom_ext <| by simp [inFirstCols, rowSubst, ← C_mul', one_apply]
  let v : WeylIndexFamily (fun _ : Φ ↦ N) κ → MatrixPoly ((_ : Φ) × N) R := nablaBasis R _ κ
  -- `φ` passes through the pairing with a basis vector, since it fixes that vector.
  have h_pass (l' : WeylIndexFamily (fun _ : Φ ↦ N) κ) (G : MatrixPoly ((_ : Φ) × N) R) :
      twoSidedSubst c g (fockPairing R G (v l')) = fockPairing R (map φ G) (v l') := by
    simpa [φ, v] using map_fockPairing φ G (v l')
  have h_schur : rowSubst (fun τ ↦ (c τ).map C) (v l) = ∑ l', (C (schur κ c l l') : R) • v l' := by
    simp [R, v, ← sum_schur_smul_nablaBasis, detPow, schur_map]
  have h_adjoint : fockPairing R (inFirstCols (s • F)) (v l) =
      ∑ l', schur κ c l l' • fockPairing R (map φ (inFirstCols F')) (v l') := by
    rw [← h_subst, ← inFirstCols.comp_apply, h_split]
    simp [φ, R, fockPairing_rowSubst, h_schur, C_mul']
  have h_smul : s • firstColsCoord κ F l = firstColsCoord κ (s • F) l := by
    simp [firstColsCoord, smul_comm s]
  rw [h_smul, firstColsCoord, h_adjoint]
  simp only [firstColsCoord, map_sum, map_smul, h_pass, smul_sum, smul_comm (schur ..), R, v]

end New.Rows

end StackedDeterminants

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluedLattices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gluing: residue rings, divided lattices, the congruence group and glued lattices

This file sets up the change of lattice at the chosen places for a divided splitting
`V : New.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. It introduces the residue rings
modulo `ϖ²` and `ϖ²Q`, the conjugate kernel vector and the kernel summed over classes. It then
defines divided lattices, the congruence group of matrices that are `1` modulo `ϖ`, and product
forms. It constructs, for every matrix `s` modulo `ϖ²`, a lattice glued for `s`, and writes the
datum of the lift at `γ⁻¹ x` as a sum over the congruence group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reducedInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `New.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `New.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `New.Rows.cartanProduct`.
* The datum. `New.Rows.DividedSplitting.exists_isGlued`: for every `s` there is a lattice glued for
  `s`. `New.Rows.DividedSplitting.IsGlued.indicator_eq_sum`: the datum of the lift at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.
-/

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

section DividedSplitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Modulus _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Gf _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.LevelPlaces _root_.Quotient _root_.Ideal.Quotient _root_.Set.Quotient

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E} (O : DescentPair E r n)

/-! ### The splitting and the generator `ϖ` -/

variable {N m a O} {z : r ↪ m}

namespace DividedSplitting

/-- Let `T` be a matrix modulo `ϖ² Q = O.levelModulus 2`, with `Q` the product of the twist places,
and let `inclMatrix _ u` be the matrix whose `j`-th column is the basis vector `u j`. Then `ϖ T` and
`ϖ • inclMatrix _ u` agree modulo `ϖ²` if and only if `T` reduces to that inclusion matrix in the
residue field of every chosen place, the place of index `inl i` among the chosen and the twist
places. -/
lemma genResidue_smul_eq_inclMatrix_iff (V : DividedSplitting N m a O z) [DecidableEq n]
    {k c : Type} [DecidableEq k] (T : Matrix k c (O.levelModulus 2).ResidueRing) (u : c → k) :
    V.genResidue • T.map reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
      ∀ i : O.ChosenIndex,
        T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u := by
  -- Write `T = inclMatrix u + X` with `X` integral.
  choose X hX using show ∀ (a : k) (b : c), ∃ x : Ô E,
      inclMatrix (O.levelModulus 2).ResidueRing u a b + (O.levelModulus 2).reduction x = T a b from
    fun a b ↦ ((add_left_surjective _).comp (reduction_surjective _)) (T a b)
  -- Chinese remainder theorem: `X ≡ 0` modulo `ϖ` iff `X` vanishes at every place
  -- `O.chosenPlace i`.
  have h_crt : (∀ a b, (O.levelModulus 1 false).reduction (X a b) = 0) ↔
      ∀ i a b, Valued.v ((X a b).val (O.chosenPlace i)) < 1 := by
    simpa [← ext_iff] using matrix_eq_iff_map_modulusResidue_eq O.isConjApart_chosenPlace.injective
      O.ideal_levelModulus_one_false (x := (of X).map (O.levelModulus 1 false).reduction) (y := 0)
  -- Both `ϖ X ≡ 0` modulo `ϖ²` and `X ≡ 0` modulo `ϖ` say that `ϖ⁻¹ X` is integral.
  have h_smul_iff :
      V.genResidue • T.map reduceToChosenModulusSq =
          V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
        ∀ a b, (O.levelModulus 1 false).reduction (X a b) = 0 := by
    simp [inclMatrix, apply_ite reduceToChosenModulusSq, ← ext_iff, ← hX, ← map_mul,
      reduction_levelModulus_eq_zero_iff, sq, mul_add, mul_assoc, Matrix.one_apply]
  have h_levelResidueAt_iff (i : O.ChosenIndex) :
      T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u ↔
        ∀ a b, Valued.v ((X a b).val (O.chosenPlace i)) < 1 := by
    simp [inclMatrix, apply_ite (levelResidueAt (inl i)), ← ext_iff, ← hX, Matrix.one_apply,
      -elim_inl]
    -- The place at the index `inl i` is `O.chosenPlace i` by definition.
    rfl
  simp only [h_smul_iff, h_crt, h_levelResidueAt_iff]

end DividedSplitting

end DividedSplitting

/-!
## The conjugate kernel vector and the kernel summed over classes

The theta kernels (`New.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`New.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`New.fockLetters` and `New.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.
-/

/-! ## Divided lattice points, the congruence group and product forms -/

section GluedForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.New.Gf _root_.Units _root_.GRHReadable.New.Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

section

omit [DecidableEq m] [Fintype a] in
/-- Let `V` split the indices `n` as `N ⊕ m`, with the embedding `V.fixedEmb : r ↪ N`, and let `s`
be an `a × N` matrix modulo `ϖ²`. Consider the integral unitary `N × N` matrices whose reduction
fixes the rows `V.stackOverGenScalar s` modulo `ϖ²` and has the columns of the identity off
`V.fixedEmb` modulo `ϖ² Q` (`rowFixingLevel`). Each of them reduces to `1` at every chosen place,
that is, lies in the level `levelOf O.chosenPlace ⊥`. -/
lemma rowFixingLevel_le_levelOf (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb ≤
      levelOf O.chosenPlace ⊥ := by
  rintro _ ⟨k, ⟨-, h_rows⟩, rfl⟩
  -- The lower rows of `V.stackOverGenScalar s` are `genResidue • 1`, and they are fixed by the
  -- reduction of `k`.
  have h_fix :
      V.genResidue • ((O.levelModulus 2).reductionGL k).val.map reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing id := by
    simpa [DividedSplitting.stackOverGenScalar, inclMatrix, -factor_reductionGL] using
      congrArg toRows₂ h_rows
  -- It remains that `k` reduces to `1` at each chosen place.
  refine ⟨k, funext fun i ↦ ext ?_, rfl⟩
  exact (reductionGL_map_modulusResidue ..).symm.trans
    ((V.genResidue_smul_eq_inclMatrix_iff _ id).1 h_fix i)

end

namespace DividedSplitting

/-! ### Product forms and the construction of glued lattices -/

/-- For a pair `h = (h.1, h.2)` of points on `V″` and `V°` and a vector `y` of weight `O.colsPlus`
on `V″`, the linear map sending a vector `η` of weight `O.colsMinus` on `V°` to the form on `V` that
is supported on the class of `U.block V.ε h * γ`, the block diagonal point of `h` times the matrix
of the lattice `L`. Its value there (`classForm`) is the product `cartanProduct V.ε 1 y η` of `y`
and `η`, moved by the identity. -/
def productForm (V : DividedSplitting N m a O z) (L : DividedLattice O) (h : Gf E N × Gf E m)
    (y : WeylIndex N O.colsPlus → ℂ) :
    (WeylIndex m O.colsMinus → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (U.block V.ε h * L.point) ∘ₗ cartanProduct V.ε 1 y

end DividedSplitting

end GluedForms

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.LineCoordinates
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The polynomial map ζ, the datum Ψ^add and the series Υ; norm, degree and denominator of ζ

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for the standard
definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1 plus
signs. This file defines the constant rows 𝖼, the datum Ψ^add and the series Υ, which is built from
theta kernels of definite spaces. It also defines the polynomial map ζ to the Weyl module of μ⁺ with
P_V = P_{ζ(z)}(X). Here P_V has one determinant det(𝖼; X z) for each column of μ⁺, with variables X
in the positive basis vectors of W_j and variables z in W^add. This file bounds the norm, the degree
and the denominator of ζ.

## Main definitions and results

* `New.HasWeightNormSqLe`, `New.HasWeightNormSqLeIf`: "F has weight κ and squared norm at most b",
  outright or under a condition. Under finite products the weights add and the bounds multiply.
* `New.Data.constantRows`, `New.Data.stackedDetProdCoords`: the matrices 𝖼 of 2m constant rows, one
  for each column of μ⁺ at each infinite place (`New.Data.DetIndex`), and the coordinates of ζ.
* `New.Data.addedDatum`, `New.Data.leftSideSeries`: the datum Ψ^add on W^add and the series Υ.
* `New.Data.toPoly_stackedDetProdCoords`, `New.Data.weylNormSq_comp_eval_stackedDetProdCoords_le`:
  P_V is the polynomial of ζ, and when the entries of Y and the values of z are small, the squared
  norm of ζ(z) is bounded.
* `New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`: ζ is homogeneous of one
  degree `d`, and one integer `H ≤ (d ^ d) ^ 3` clears its denominators.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.DetIndex`: the columns of μ⁺ at the place τ. The number of those of height h < r₊ is
  `(untwistedDescentPair j).colsPlus τ h`, and Δ′ = `D.reducedHalfGap` have height r₊.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.ChoiceIndex`: the choices, each a matrix Λ modulo ϖ² with a class h♭ of U(W♭) and rows
  for the columns of height r₊ (`New.Data.RowChoice`).
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors` for related work.
-/

noncomputable section

/-! ## Norm bounds for products of semi-invariants -/

section SemiInvariantNorm

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]

/-- `F` is the polynomial (`toPoly`) of a coordinate vector `ξ` of weight `κ` whose squared norm for
the Gram matrix of `κ` (`weylNormSq`) is at most `b`. -/
def New.HasWeightNormSqLe (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) : Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ weylNormSq ξ ≤ b

/-- A bound on the squared norm of a coordinate vector is nonnegative. -/
lemma New.HasWeightNormSqLe.nonneg {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ} {b : ℝ}
    (hF : HasWeightNormSqLe κ F b) : 0 ≤ b := by
  obtain ⟨ξ, -, hξ_le⟩ := hF
  exact (weylNormSq_nonneg ξ).trans hξ_le

lemma New.HasWeightNormSqLe.one :
    HasWeightNormSqLe (0 : Φ → ℕ → ℕ) (1 : MatrixPoly (Σ _ : Φ, n) ℂ) 1 := by
  -- The coordinate vector is evaluation at `0`; its polynomial is an empty product of minors.
  have h_kernel : weylKernel (fun _ : Φ ↦ n) 0 (0 : (Σ _ : Φ, n) × ℕ → ℂ) = 1 := by
    simp [weylKernel, highestPoly, tableauPoly]
  refine ⟨weylEval (fun _ ↦ n) 0 0, by rw [toPoly_weylEval, h_kernel], ?_⟩
  simp [weylNormSq, GL.star_weylEval, h_kernel]

/-- If `F` is the polynomial of a vector of the Weyl module of weight `κ` with squared norm for the
Gram matrix at most `b` (`HasWeightNormSqLe`), and likewise `G` for `κ'` and `c`, then `F * G` has
weight `κ + κ'` and squared norm at most `b * c`. -/
lemma New.HasWeightNormSqLe.mul {κ κ' : Φ → ℕ → ℕ} {F G : MatrixPoly (Σ _ : Φ, n) ℂ} {b c : ℝ}
    (hF : HasWeightNormSqLe κ F b) (hG : HasWeightNormSqLe κ' G c) :
    HasWeightNormSqLe (κ + κ') (F * G) (b * c) := by
  obtain ⟨ξ, hξ, hξ_le⟩ := hF
  obtain ⟨η, hη, hη_le⟩ := hG
  -- The product of two semi-invariants is a semi-invariant of the sum of the weights.
  have hFG_mem : F * G ∈ nablaFamily ℂ (fun _ : Φ ↦ n) (κ + κ') := by
    rw [nablaFamily, diagramWeight_add]
    exact SetLike.mul_mem_graded (range_toPoly.le ⟨ξ, hξ⟩) (range_toPoly.le ⟨η, hη⟩)
  obtain ⟨ζ, hζ : toPoly (fun _ ↦ n) (κ + κ') ζ = F * G⟩ := range_toPoly.ge hFG_mem
  have hζ_le : weylNormSq ζ ≤ weylNormSq ξ * weylNormSq η :=
    weylNormSq_le_mul_of_toPoly_eq (by rw [hζ, hξ, hη])
  exact ⟨ζ, hζ, hζ_le.trans
    (mul_le_mul hξ_le hη_le (weylNormSq_nonneg η) ((weylNormSq_nonneg ξ).trans hξ_le))⟩

/-- Under a finite product the weights add and the bounds on the squared norm multiply. -/
lemma New.HasWeightNormSqLe.prod {ι : Type*} {s : Finset ι} {κ : ι → Φ → ℕ → ℕ}
    {F : ι → MatrixPoly (Σ _ : Φ, n) ℂ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, HasWeightNormSqLe (κ i) (F i) (b i)) :
    HasWeightNormSqLe (∑ i ∈ s, κ i) (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasWeightNormSqLe.one
  | cons i s hi ih => simpa using (hF i (by simp)).mul (ih fun j hj ↦ hF j (by simp [hj]))

/-- `F` is the polynomial of a coordinate vector `ξ` of weight `κ`, and if the condition `p` holds,
the squared norm of `ξ` is at most `b`. -/
def New.HasWeightNormSqLeIf (p : Prop) (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) :
    Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ (p → weylNormSq ξ ≤ b)

/-- `F` has weight `κ` and, under `p`, squared norm at most `b` exactly when it has weight `κ` and
squared norm at most some `c` with `c ≤ b` under `p`. -/
lemma New.hasWeightNormSqLeIf_iff {p : Prop} {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ}
    {b : ℝ} :
    HasWeightNormSqLeIf p κ F b ↔ ∃ c : ℝ, HasWeightNormSqLe κ F c ∧ (p → c ≤ b) :=
  ⟨fun ⟨ξ, hξ, hξ_le⟩ ↦ ⟨weylNormSq ξ, ⟨ξ, hξ, le_rfl⟩, hξ_le⟩,
    fun ⟨_, ⟨ξ, hξ, hξ_le⟩, hc_le⟩ ↦ ⟨ξ, hξ, fun hp ↦ hξ_le.trans (hc_le hp)⟩⟩

/-- If each `F i` has weight `κ i` and, under `p`, squared norm at most `b i`, then the product has
weight `∑ κ i` and, under `p`, squared norm at most `∏ b i`. -/
lemma New.HasWeightNormSqLeIf.prod {p : Prop} {ι : Type*} {s : Finset ι} {κ : ι → Φ → ℕ → ℕ}
    {F : ι → MatrixPoly (Σ _ : Φ, n) ℂ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, HasWeightNormSqLeIf p (κ i) (F i) (b i)) :
    HasWeightNormSqLeIf p (∑ i ∈ s, κ i) (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  -- Each factor has an unconditional bound `c i`, and `c i ≤ b i` under `p`.
  choose! c hc hc_le using fun i hi ↦ hasWeightNormSqLeIf_iff.1 (hF i hi)
  refine hasWeightNormSqLeIf_iff.2 ⟨∏ i ∈ s, c i, HasWeightNormSqLe.prod hc, fun hp ↦ ?_⟩
  exact Finset.prod_le_prod₀ (fun i hi ↦ (hc i hi).nonneg) fun i hi ↦ hc_le i hi hp

open _root_.GRHReadable.Matrix _root_.Matrix in
/-- For the weight with one column of height `h < card N` at `τ`, the kernel `weylKernel` at `y`
(the highest weight polynomial at `yᵀ x`) is the leading `h × h` minor of `yᵀ x` in block `τ`. -/
lemma New.eval_weylKernel_single_eq_det {N : Type} [Fintype N] [DecidableEq N] (τ : Φ) {h : ℕ}
    (h_lt : h < Fintype.card N) (y x : (Σ _ : Φ, N) × ℕ → ℂ) :
    (weylKernel (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) y).eval x =
      (of fun a b : Fin h ↦ ∑ u : N, y (⟨τ, u⟩, a) * x (⟨τ, u⟩, b)).det := by
  -- Of the leading minors in `highestPoly`, only the one of size `h` at `τ` has nonzero exponent.
  simp [weylKernel, highestPoly, tableauPoly, minor, det_apply, rowSubst,
    Fin.val_eq_val _ ⟨h, h_lt⟩, Pi.single_apply, ite_apply, apply_ite]

open _root_.GRHReadable.Matrix _root_.Matrix in
/-- Let a function `F` of `h` columns be the sum, over the `h`-subsets `S` of `N`, of the minor on
`S` times the value of `F` at the unit columns on `S`. Take the weight whose diagram is one column
of height `h < card N` at the place `τ` in `Φ` and is empty at the other places; `WeylIndex` indexes
a basis of its Weyl module. Then `F` is the polynomial `toPoly ξ` = ∑ (G ξ)ᵢ bᵢ of a vector `ξ`,
where G is the Gram matrix and the bᵢ are the basis products of minors, and the squared norm
`weylNormSq ξ` = ξ* G ξ is the sum of the squared moduli of these values. -/
lemma New.exists_toPoly_single_eq {N : Type} [Fintype N] [LinearOrder N] [DecidableEq N]
    (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N) (F : Matrix N (Fin h) ℂ → ℂ)
    (h_expand : ∀ X : Matrix N (Fin h) ℂ, F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det * F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))) :
    ∃ ξ : WeylIndex N (Pi.single τ (Pi.single h 1) : Φ → ℕ → ℕ) → ℂ,
      (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
        (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
          F (.of fun (u : N) (a : Fin h) ↦ x (⟨τ, u⟩, a))) ∧
      weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))‖ ^ 2 := by
  -- `unit S` is the array of the unit columns on `S`; evaluation at it has the minor on `S` as its
  -- polynomial. The vector `ξ` combines these evaluations with the values `c S` of `F`.
  let κ : Φ → ℕ → ℕ := Pi.single τ (Pi.single h 1)
  let unit (S : Set.powersetCard N h) : (Σ _ : Φ, N) × ℕ → ℂ := fun (⟨_, u⟩, a) ↦
    if ha : a < h then (1 : Matrix N N ℂ) u (enumSubset S ⟨a, ha⟩) else 0
  have h_minor (S : Set.powersetCard N h) (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (weylKernel (fun _ ↦ N) κ (unit S)).eval x =
        ((of fun u (a : Fin h) ↦ x (⟨τ, u⟩, a)).submatrix (enumSubset S) id).det := by
    rw [eval_weylKernel_single_eq_det τ h_lt]
    simp [unit, one_apply, Matrix.submatrix]
  let c (S : Set.powersetCard N h) : ℂ := F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))
  let ξ : WeylIndex N κ → ℂ := ∑ S, c S • weylEval (fun _ ↦ N) κ (unit S)
  have h_eval (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (toPoly (fun _ ↦ N) κ ξ).eval x = F (.of fun u a ↦ x (⟨τ, u⟩, a)) := by
    rw [h_expand]
    simp [ξ, c, toPoly_weylEval, MvPolynomial.smul_eval, h_minor, mul_comm]
  refine ⟨ξ, h_eval, ?_⟩
  -- The pairing of `ξ` with evaluation at `unit S` is the value `c S` of its polynomial there.
  have h_pair (S : Set.powersetCard N h) :
      weylEval (fun _ ↦ N) κ (unit S) ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = c S := by
    simp [← GL.eval_toPoly, h_eval, c, unit, Matrix.submatrix, Matrix.one_apply]
  have h_unit (S : Set.powersetCard N h) : star (unit S) = unit S := by
    ext ⟨⟨τ', u⟩, a⟩
    simp [unit, one_apply, apply_dite (starRingEnd ℂ), apply_ite (starRingEnd ℂ)]
  have h_star : star ξ = ∑ S, star (c S) • weylEval (fun _ ↦ N) κ (unit S) := by
    simp_rw [ξ, star_sum, star_smul, GL.star_weylEval, h_unit]
  have h_sum : star ξ ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = ∑ S, star (c S) * c S := by
    simp_rw [h_star, sum_dotProduct, smul_dotProduct, h_pair, smul_eq_mul]
  rw [weylNormSq, h_sum]
  simp [c, Complex.conj_mul', ← Complex.ofReal_pow]

open _root_.GRHReadable.Matrix _root_.Matrix in
/-- Take the weight whose diagram is one column of height `h < card N` at the place `τ` in `Φ` and
is empty at the other places; `WeylIndex` indexes a basis of its Weyl module. The determinant of the
matrix `((0; X) | Z)`, with variables `X` in `h` columns and with columns indexed through `e`, is
the polynomial `toPoly ξ` = ∑ (G ξ)ᵢ bᵢ of a vector `ξ`, where G is the Gram matrix and the bᵢ are
the basis products of minors. The squared norm `weylNormSq ξ` = ξ* G ξ is at most the product of the
squared lengths of the columns of `Z`. -/
lemma New.exists_toPoly_eq_det_and_weylNormSq_le {a N c : Type} [Fintype a] [DecidableEq a]
    [Fintype N] [DecidableEq N] [Fintype c] (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N)
    (e : a ⊕ N ≃ Fin h ⊕ c) (Z : Matrix (a ⊕ N) c ℂ) :
    ∃ ξ : WeylIndex N (Pi.single τ (Pi.single h 1) : Φ → ℕ → ℕ) → ℂ,
      (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
        (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
          (((fromRows 0 (of fun (u : N) (b : Fin h) ↦ x (⟨τ, u⟩, b))).fromCols Z).submatrix
            id e).det) ∧
      weylNormSq ξ ≤ ∏ b : c, ∑ x : a ⊕ N, ‖Z x b‖ ^ 2 := by
  -- Expand along the first `h` columns. Up to sign the coordinates are the complementary minors;
  -- the Cauchy–Binet formula and Hadamard's inequality bound the sum of their squared moduli.
  let _ : LinearOrder N := .lift' (Fintype.equivFin N) (Equiv.injective _)
  let one : Matrix (a ⊕ N) (a ⊕ N) ℂ := 1
  let F (X : Matrix N (Fin h) ℂ) : ℂ :=
    ((fromCols (one.submatrix id Sum.inr * X) Z).submatrix id e).det
  have h_rows (X : Matrix N (Fin h) ℂ) : one.submatrix id Sum.inr * X = fromRows 0 X := by
    ext (u | u) b <;> simp [one, mul_apply, one_apply]
  have h_unit (S : Set.powersetCard N h) :
      one.submatrix id Sum.inr * (1 : Matrix N N ℂ).submatrix id (enumSubset S) =
        one.submatrix id (Sum.inr ∘ enumSubset S) := by
    ext
    simp [mul_apply, one_apply]
  have h_expand (X : Matrix N (Fin h) ℂ) : F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det *
        F ((1 : Matrix N N ℂ).submatrix id (enumSubset S)) := by
    simp only [F, h_unit]
    exact det_fromCols_eq_sum_minors e Sum.inr X Z
  obtain ⟨ξ, h_eval, h_norm⟩ := exists_toPoly_single_eq τ h_lt F h_expand
  refine ⟨ξ, fun x ↦ by simp only [h_eval, F, h_rows], ?_⟩
  calc weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖((fromCols (one.submatrix id (Sum.inr ∘ enumSubset S)) Z).submatrix id e).det‖ ^ 2 := by
        simp only [h_norm, F, h_unit]
    _ ≤ ∏ b, ∑ x, ‖Z x b‖ ^ 2 := sum_norm_det_fromCols_sq_le e .inr Z

end SemiInvariantNorm

namespace New.Data

/-!
## Index sets, constant rows, datum and series

`modKernelStdSpace S a b 𝔪 Ψ P` is the theta kernel of a space `S` and a standard definite space,
with characters `a`, `b`, a function `Ψ` on matrices modulo `𝔪` and a polynomial `P`.
`New.stdClassSum K` is the class sum of level `K` on a standard definite space. `New.inclMatrix` is
the matrix of a map of index sets.
-/

section LineDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.Fintype _root_.GRHReadable.New.U _root_.Sum _root_.Equiv

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : D.LiftIndex)

/-- The chosen representative h♭ in U(W♭)(𝔸_f) of the class in `i`. -/
abbrev RowChoice.classRep (i : D.RowChoice) : Gf D.E D.FlatIndex := i.1.out

/-- The row indices chosen in `i`: `i.rows τ k` is the k-th list of 2m rows at the place τ. -/
abbrev RowChoice.rows (i : D.RowChoice) :
    D.Φ → Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex := i.2

/-- A bijection, chosen from equality of cardinalities, from 2m indices together with those of V″
to `D.posRank j = k + j − 1` indices together with those of W^add. -/
def posEquiv : Fin (2 * D.m) ⊕ FirstFactorIndex j ≃ Fin (D.posRank j) ⊕ AddedIndex j :=
  equivOfCardEq <| by
    -- `↓` counts `D.RowIndex` as a whole; what is left is `D.r + j = D.posRank j + D.m`
    simp [↓card_rowIndex]
    grind

/-- The reduction homomorphism O_E/ϖ²Q → O_E/ϖ², where ϖ is the product of the chosen places and Q
the product of the places in `ϑ.Q`. -/
abbrev forgetTwist : (D.twistModulus ϑ 2).ResidueRing →+* (D.untwistedModulus 2).ResidueRing :=
  reduceToChosenModulusSq

/-- The datum Ψ^add on matrices `z` modulo ϖ²Q with columns in W^add, for the matrix Λ = `u` modulo
ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen places). It is `0` unless
the columns on E^{3m−j} and W♭ are those of the identity matrix on `FirstFactorIndex j`. In that
case it is ψ_Λ^inv(z′), the sum over `g` in GL_{3m}(O_E/ϖ²) of ψ_Λ (`New.Rows.traceChar u`,
y ↦ ψ(tr(y Λ)) for a primitive additive character ψ) at z′ g, where z′ consists of the columns on
E^{3m} modulo ϖ². -/
def addedDatum (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (z : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  if z.submatrix id (Sum.map id Sum.inl) = inclMatrix (D.twistModulus ϑ 2).ResidueRing
    (.map (inr ∘ inr) id)
    then
    ∑ g : GL D.CarrierIndex _, traceChar u (z.toCols₂.toCols₂.map (forgetTwist ϑ) * g.1)
  else 0

end LineDefs

/-!
## The polynomial map ζ

The polynomial P_V, which is `New.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `D.FirstFactorIndex j`.
-/

section LineCoordinates

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Rows _root_.Fintype _root_.GRHReadable.New.«GL» _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Complex _root_.Matrix.Module
open _root_.Finset hiding map
open _root_.GRHReadable.Finset

variable {P : Parameters} {D : Data P}

/-- Let `Z` have the `2 m + card (FirstFactorIndex j)` rows of a determinant det(𝖼; X z) at `j`, and
as columns the last `D.posRank j - h ≤ j` of the `D.posRank j` positive indices of W_j and the
indices `AddedIndex j` of W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}, at most `12 m + 1` columns in all. If its
entries are at most `M ^ 4`, for the integers `m = D.m` and `M = D.M` of the data, the product of
the squared lengths of its columns is at most `(M ^ 9) ^ (12 m + 1)`. -/
lemma prod_sum_norm_sq_le_M_pow (j : D.LiftIndex) {h : ℕ} (h_rest : D.posRank j - h ≤ j)
    {Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ}
    (hZ : ∀ (a : Fin (2 * D.m) ⊕ FirstFactorIndex j) (b : Fin (D.posRank j - h) ⊕ AddedIndex j),
      ‖Z a b‖ ≤ D.M ^ 4) :
    ∏ b : Fin (D.posRank j - h) ⊕ AddedIndex j,
      ∑ a : Fin (2 * D.m) ⊕ FirstFactorIndex j, ‖Z a b‖ ^ 2 ≤
      (↑(D.M ^ 9) : ℝ) ^ (12 * D.m + 1) := by
  have h_rows : card (Fin (2 * D.m) ⊕ FirstFactorIndex j) = D.r + 11 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin, card_rowIndex]
  have h_cols : card (Fin (D.posRank j - h) ⊕ AddedIndex j) ≤ 12 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin]
  -- Each column has squared length at most `(r + 11 m + 1) M ^ 8 ≤ M ^ 9`.
  have h_col (b : Fin (D.posRank j - h) ⊕ AddedIndex j) :
      ∑ a, ‖Z a b‖ ^ 2 ≤ (D.M ^ 9 : ℝ) := calc
    _ ≤ ∑ _a : Fin (2 * D.m) ⊕ FirstFactorIndex j, (D.M ^ 4 : ℝ) ^ 2 :=
        sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ a b) 2
    _ = (D.r + 11 * D.m + 1 : ℕ) * (D.M ^ 4 : ℝ) ^ 2 := by
        rw [sum_const, card_univ, h_rows, nsmul_eq_mul]
    _ ≤ D.M ^ 9 := D.le_of_hasLogBound
  refine (prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦ h_col b).trans ?_
  simpa using pow_le_pow_right₀ (D.le_of_hasLogBound : (1 : ℝ) ≤ D.M ^ 9) h_cols

/-- The entries that a specialisation by `z` and `φ` puts into the determinants have norm at most
`M ^ 4`, where `M = D.M`. -/
structure IsSmallSpecialization (j : D.LiftIndex) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (φ : ℂ →+* ℂ) (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) : Prop where
  /-- `φ` of every conjugate of an entry of `Y` has norm at most `M ^ 4`. -/
  norm_entry_le (τ : D.Φ) (a b : D.FlatIndex) : ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4
  /-- `φ` of every value of `z` has norm at most `M ^ 4`. -/
  norm_value_le (x : D.Φ × FirstFactorIndex j × AddedIndex j) : ‖φ (z x)‖ ≤ D.M ^ 4

/-- The polynomial `Q` in the variables of the columns of W^add is homogeneous of degree `d`, and
its coefficients lie in the ring generated by the conjugates of the entries of `Y`. -/
structure IsHomogeneousOverEntries (j : D.LiftIndex) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (d : ℕ) (Q : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ) : Prop where
  /-- `Q` is multiplied by `c ^ d` when the variables are multiplied by `c ≠ 0`. -/
  aeval_smul_X (c : ℂ) (hc : c ≠ 0) :
    aeval (fun x : D.Φ × FirstFactorIndex j × AddedIndex j ↦ c • MvPolynomial.X x) Q = c ^ d • Q
  /-- `Q` has its coefficients in every subring of `ℂ` that contains all the `Φ τ (Y a b)`. -/
  mem_range (A : Subring ℂ) (hA : ∀ (τ : D.Φ) (a b : D.FlatIndex), Φ τ (Y a b) ∈ A) :
    Q ∈ (MvPolynomial.map A.subtype).range

end LineCoordinates

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.DefiniteKernelSize
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational equivariance, integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. Moving these points by rational elements acts through the two-sided substitutions
`New.Rows.twoSidedSubst`. Here `p` is a number whose prime divisors in `E` are the places at which
integrality is asked. The file builds the normalising constant `New.Rows.modKernelScale` and bounds
the conjugates of a polynomial `Q` homogeneous of degree `d` on polydiscs.

## Main definitions and results

* `New.Rows.modKernelStdSpace_embFin_mul`: moving the points by rational elements substitutes the
  variables of `Q` (`New.Rows.twoSidedSubst`) and multiplies by determinants.
* `New.Rows.IsModKernelScale`, `New.Rows.exists_ne_zero_isModKernelScale`: after one
  normalising constant, kernels with `p`-integral input are `p`-integral and, under bounds on the
  sizes of the input, their conjugates are bounded.

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
* `New.Rows.twoSidedSubst`: the substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the
  entries of `N × L` matrices `x_τ`.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.New.Parameters _root_.RingHom _root_.Real.RingHom _root_.NeZero
open _root_.NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- Let `a`, `b` be automorphic characters of `U(1)` (`AutChar`) with exponents `e`, `e'` at the
infinite places and residue characters `ψ`, `ψ'`. Translating the finite adelic points `g`, `h` by
the finite parts (`embFin`) of rational points `γ`, `γ'` substitutes
`x_τ ↦ (Φ τ γ'⁻¹)ᵀ x_τ (Φ τ γ)ᵀ` in `Q` (`twoSidedSubst`) and multiplies the kernel by
`∏ τ, Φ τ (det γ') ^ (-e τ) * Φ τ (det γ) ^ e' τ`. Here `(1, g)` has trivial real part, and `Φ τ` is
the complex embedding of `E` that the CM type chooses at the place `τ`. -/
lemma modKernelStdSpace_embFin_mul {a b : AutChar E} {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ)
    (hb : b.HasWeight e' ψ') (𝔪 : Modulus E) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × N × L) ℂ) (γ : U (stdSpace E L).J)
    (γ' : U (stdSpace E N).J) (g : Gf E L) (h : Gf E N) :
    modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q
        (1, (stdSpace E L).embFin γ * g) ((stdSpace E N).embFin γ' * h) =
      (∏ τ : InfinitePlace E,
          Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) *
        modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ
          (twoSidedSubst (fun τ : InfinitePlace E ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (γ : Matrix L L E).map (Φ τ)) Q) (1, g) h := by
  -- The kernel is invariant under the rational points `γ⁻¹`, `γ'⁻¹`. They cancel the finite
  -- translations and leave the real point `(x, y)`, which lies in the maximal compact
  -- subgroups (the spaces are definite) and acts on the Fock vector by substitution and a scalar.
  let S : Space E L 1 := stdSpace E L
  let T : Space E N 1 := stdSpace E N
  let x : GInf E (1 : L → ℤˣ) := (S.ratEmbed γ⁻¹).1
  let y : GInf E (1 : N → ℤˣ) := (T.ratEmbed γ'⁻¹).1
  have hx : S.ratEmbed γ⁻¹ * (1, S.embFin γ * g) = (x, g) := by ext1 <;> simp [x, embFin]
  have hy : T.ratEmbed γ'⁻¹ * (1, T.embFin γ' * h) = (y, h) := by ext1 <;> simp [y, embFin]
  have h_inv (f : 𝒮 (S.hom T)) : pairTheta S T a b f ((x, g), y, h) =
      pairTheta S T a b f ((1, S.embFin γ * g), 1, T.embFin γ' * h) := by
    rw [← hx, ← hy]
    exact (pairThetaKer S T a b).rat_mul ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩ ..
  -- All signs are `1`: every matrix is block diagonal, and the principal minors are `det` or `1`.
  -- At the place `τ` the points `x`, `y` and `x⁻¹` are the images of `γ⁻¹`, `γ'⁻¹` and `γ`.
  have hx_inv (τ : InfinitePlace E) : (↑(x τ)⁻¹ : GL L ℂ) = (Φ τ).mapMatrix (γ : Matrix L L E) := by
    simp [← stdSpace_ratEmbed_apply γ τ, x, S]
  have h_real : realPairWeil e e' (x, y) (Fock.polyVector (realSigns E (homSigns 1 1)) Q) =
      (∏ τ, Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) •
        Fock.polyVector _ (twoSidedSubst (fun τ ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
          (fun τ ↦ (γ : Matrix L L E).map (Φ τ)) Q) := by
    rw [realPairWeil_polyVector e e' (x := x) (y := y) (by simp) (by simp)]
    simp only [hx_inv, x, y, S, T, stdSpace_ratEmbed_apply]
    simp [← map_det, ← mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  rw [modKernelStdSpace, modKernel, ← h_inv, pairTheta, modDatum, pairWeil_integrated_all, h_real]
  simp [modKernel, pairTheta, modDatum, pairWeil_integrated_fin, S, T]

omit [WeilData E]
/-- If the finite adelic points `g`, `g'` have integral invertible components at all primes above
`p`, so does their block sum `diag(g, g')`. -/
lemma blockSumOne_mem_integralAbove {p : ℕ} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ integralAbove L p) (hg' : g' ∈ integralAbove N p) :
    U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  rw [mem_localLevel] at hg hg' ⊢
  simpa [mem_intGL, Gf.atPlace, U.sum, ← map_inv, and_and_and_comm] using
    fun w hw ↦ And.intro (hg w hw) (hg' w hw)

/-- The embedding of rational points into finite adelic points commutes with block sums. -/
lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by
  refine Subtype.ext ((stdSpace_embFin _).trans ?_)
  ext (i | i) (j | j) <;> simp [U.sum]

/-- Let `γ`, `γ'` be rational unitary points, embedded in the finite adelic groups by `stdEmbFin`,
and let `g`, `g'` be finite adelic points. If `γ g` and `γ' g'` have integral invertible components
at all primes above `p`, so does the product of the block sums `diag(γ, γ')` and `diag(g, g')`. -/
lemma blockSumOne_mul_mem_integralAbove {p : ℕ} {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J}
    {g : Gf E L} {g' : Gf E N} (hg : stdEmbFin γ * g ∈ integralAbove L p)
    (hg' : stdEmbFin γ' * g' ∈ integralAbove N p) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  simpa [stdEmbFin_blockSumOne, ← map_mul] using blockSumOne_mem_integralAbove hg hg'

/-- The constant that normalises the theta kernels of the standard definite spaces `I_L`, `I_N`
over the field `D.E = P.E s` of the data `D`, where `s = D.towerExp` is its exponent in the tower
over `K = ℚ(√-P.d)`, for polynomials homogeneous of degree `d`. It is built from the principal
level `D.M` (a product of two primes), the number `P.vacuumScale s` that makes the values of the
vacuum of rank one (`Space.vacElem`) integral, and the scale `P.jetScale s` of the Taylor series. -/
noncomputable def modKernelScale (L N : Type) [Fintype L] [Fintype N] {P : Parameters} (D : Data P)
    (d : ℕ) : ℂ :=
  (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) *
    P.vacuumScale D.towerExp ^ card (N × L) * (D.M ^ 2 * P.d * P.jetScale D.towerExp) ^ d

variable (L N) in
omit [DecidableEq L] [DecidableEq N] in
lemma modKernelScale_ne_zero {P : Parameters} (D : Data P) (d : ℕ) :
    modKernelScale L N D d ≠ 0 := by
  simp [modKernelScale, NeZero.ne]
/-- Let `Q` be homogeneous of degree `d`. Take `s` times the datum (`vacuumDatum`) that is `Ψ` at
the places dividing `𝔪` and elsewhere the vacuum, and translate it (`pairWeil`) by the adelic points
`(1, g)`, `(1, h)` with trivial real parts and finite parts `g`, `h`. The pairing `Q(∂) F (0)`
(`jet`) of `Q` with the Taylor series `F` of its theta function at scale `t` is `s * t ^ d` times
the theta kernel `modKernelStdSpace`. -/
lemma jet_jetSeries_pairWeil_vacuumDatum {P : Parameters} {D : Data P} {d : ℕ} {a b : AutChar D.E}
    {𝔪 : Modulus D.E} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ} (hQ : Q.IsHomogeneous d) (g : Gf D.E L)
    (h : Gf D.E N) (s t : ℂ) :
    jet ℂ Q (((stdSpace D.E L).hom (stdSpace D.E N)).jetSeries t
        (pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
          (s • (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val))) =
      s * t ^ d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  -- The kernel is the theta series of the translated datum integrated against `Q`, since finite
  -- points commute with `integrated`.
  have h_kernel : modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      V.θ (V.integrated (Fock.polyVector _ Q) (ω (vacuumDatum _ _ 𝔪 Ψ).val)) := by
    rw [← pairWeil_integrated_fin, modKernelStdSpace, modKernel, pairTheta]
    rfl
  simp [ω, V, h_kernel, jet_jetSeries_of_isHomogeneous _ hQ, mul_assoc, mul_left_comm s]

/-- Growth of a homogeneous polynomial `Q` of degree `d` under an automorphism `σ` of `ℂ`: a bound
`B` for `‖σ (Q z)‖` on the polydisc `‖σ (z i)‖ ≤ ρ` gives the bound `B * t ^ d` on the polydisc
`‖σ (z i)‖ ≤ t * ρ`. -/
lemma norm_map_eval_le_of_isHomogeneous {ι : Type*} {Q : MvPolynomial ι ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {ρ B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) {t : ℝ} (ht : 0 < t)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖σ (z i)‖ ≤ t * ρ) :
    ‖σ (Q.eval z)‖ ≤ B * t ^ d := by
  -- Scale `z` by `u = σ⁻¹ (t⁻¹)`: this divides `σ z` by `t` and `σ (Q z)` by `t ^ d`.
  let u : ℂ := σ.symm (t : ℂ)⁻¹
  have h_eval : Q.eval (fun i ↦ u * z i) = u ^ d * Q.eval z := by
    simpa [aeval_bind₁, aeval_eq_eval, -coe_aeval_eq_eval] using
      congrArg (aeval z) (isHomogeneous_iff_aeval_smul_X.1 hQ u (by simp [u, ht.ne']))
  have h_scaled : ‖σ (Q.eval fun i ↦ u * z i)‖ ≤ B :=
    hB _ fun i ↦ by simpa [u, abs_of_pos ht, inv_mul_le_iff₀ ht] using hz i
  rw [h_eval] at h_scaled
  simpa [u, abs_of_pos ht, inv_mul_le_iff₀ (pow_pos ht d), mul_comm B] using h_scaled

/-- Let `M = D.M` be the principal level of the data `D` and `d ≤ M`. For every automorphism `σ` of
`ℂ`, the number `‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω` times `2 * d + 2` is at most `(M ^ 4) ^ 2`. Here `P.d`
is the prime with `K = ℚ(√-P.d)`, and `Ω = P.bigOmega D.towerExp` is
`exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant of the field `D.E` (`γ` is Euler's
constant). -/
lemma norm_map_sq_div_bigOmega_mul_le {P : Parameters} {D : Data P} {d : ℕ} (hd : d ≤ D.M)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2) ≤ (D.M ^ 4) ^ 2 := by
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  -- `σ` fixes the natural numbers, and the claim follows from the sizes of the logarithms.
  grw [show ‖σ (D.M ^ 2 * P.d)‖ = D.M ^ 2 * P.d by simp, hd]
  exact D.le_of_hasLogBound

/-- The parameters `P` fix a prime `P.d` and `K = ℚ(√-P.d)`; the data `D` fix a field `D.E`, the
step `D.towerExp` of a cyclotomic tower over `K`, and a level `M = D.M`, a product of two primes.
Let `σ` be an automorphism of `ℂ`, and `Q` homogeneous of degree `d ≤ M` with `‖σ (Q z)‖ ≤ B`
whenever all `‖σ (z i)‖ ≤ M ^ 4`. Put `T = ‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω`, where
`Ω = P.bigOmega D.towerExp` is `exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant
of `D.E` (`γ` is Euler's constant). Then `HasConjugateGrowth σ Q T d 0 B` holds: for all `z` and
real `R` with `∑ ‖σ (z i)‖ ^ 2 ≤ T * (2 * d + 2) * R`, we have `‖σ (Q z)‖ ≤ B * exp (0 + d * R)`. -/
lemma hasConjugateGrowth_of_isHomogeneous {P : Parameters} {D : Data P} {d : ℕ} {ι : Type*}
    [Fintype ι] {Q : MvPolynomial ι ℂ} (hd : d ≤ D.M) (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B) :
    HasConjugateGrowth σ Q (‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp) d 0 B := by
  -- The hypothesis on `z` puts `σ z` in the polydisc of radius `exp R * M ^ 4`.
  intro z R hz
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  have coord_le (i : ι) : ‖σ (z i)‖ ^ 2 ≤ (exp R * D.M ^ 4) ^ 2 := calc
    _ ≤ ∑ j, ‖σ (z j)‖ ^ 2 := single_le_sum (f := fun j ↦ ‖σ (z j)‖ ^ 2) (by simp) (mem_univ i)
    _ ≤ R * (‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2)) := by rwa [mul_comm R]
    _ ≤ (exp R * D.M ^ 4) ^ 2 := by
      rw [mul_pow]
      gcongr
      · nlinarith [add_one_le_exp R]
      · exact norm_map_sq_div_bigOmega_mul_le hd σ
  rw [zero_add, exp_nat_mul]
  exact norm_map_eval_le_of_isHomogeneous hQ σ hB (exp_pos R)
    fun i ↦ le_of_sq_le_sq (coord_le i) (by positivity)

/-- The constants in the bound for the conjugates of the theta kernel are at most `exp D.x₁`. The
data `D` for the parameters `P` fix a cut-off `D.x₁` (a large integer), a rank `D.r` (a power of
`3`), a level `D.M` and a CM field `D.E = P.E s` with `s = D.towerExp`, generated over
`K = ℚ(√-P.d)` by a root of unity of order `P.q₁ s`; `P.Φ s` is the set of its infinite places, and
`P.constantBound` bounds the constants that depend on `P` only. Let `L`, `N` have at most
`D.gap = 2 * D.r ^ 8` elements, let `d ≤ D.M`, and let the ideal `𝔪` of `𝓞 D.E` contain `D.M ^ 2`.
The three factors are the cleared denominator, the number of matrices over
`𝔪.ResidueRing = 𝓞 D.E / 𝔪`, and the exponential in `Parameters.jetSizeBound`. -/
lemma M_pow_mul_card_mul_exp_le {P : Parameters} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp D.x₁ := by
  let k : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_card : (card (N × L → 𝔪.ResidueRing) : ℝ) ≤ (D.M ^ 2) ^ k := by
    rw [card_fun, card_eq_nat_card (α := 𝔪.ResidueRing), pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (𝔪.card_residueRing_le h𝔪 one_le) _
  have h_pow : ((D.M : ℝ) ^ 2) ^ k = exp (k * (2 * log D.M)) := by
    simp [exp_nat_mul, two_mul, sq, exp_add, exp_log, NeZero.pos]
  -- Insert the three size bounds; the rest is a comparison of logarithmic sizes.
  have h_log : k * (2 * log D.M) + k * (2 * log D.M) + e ≤ D.x₁ := by
    simp only [k, e, card_prod]
    norm_cast
    grw [le_abs_self P.constantBound, hd, hL, hN]
    exact D.le_of_hasLogBound
  grw [h_card, h_pow, ← exp_add, ← exp_add, h_log]

variable (L N) in
/-- The constant `c` is a scale for the theta kernels `modKernelStdSpace` of the standard definite
spaces `I_L`, `I_N` over the field `D.E` of the data `D`, for polynomials `Q` homogeneous of degree
`d` and characters `a`, `b` with exponents `ea`, `eb` at the infinite places and tame parts `ψ`,
`ψ'` (`HasWeight`): `c` times the kernel is integral at `p` when the input is, and its conjugates
are bounded when `L`, `N`, `d` and the input are. Here the principal level `D.M` is a product of
two primes, `D.gap = 2 * D.r ^ 8` with `D.r` the rank of the target (a power of `3`), and `D.x₁`
is the second cut-off of `D`, a large integer. -/
structure IsModKernelScale {P : Parameters} (D : Data P) (d : ℕ) (c : ℂ) : Prop where
  /-- Let `𝔪` contain `q * D.M ^ 2` and let the values of `Ψ` be integral at the primes coprime
  to `q`. If `p` is such a prime and `g`, `h` and the coefficients of `Q` are integral at `p`, then
  `c` times the kernel has `p`-adic norm at most `1`. -/
  norm_le_one {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1
  /-- Let `L`, `N` have at most `D.gap` elements, let `d ≤ D.M` and let `𝔪` contain
  `D.M ^ 2`. If `A` bounds all conjugates of the values of `Ψ`, and `B` bounds `σ ∘ Q` on the
  polydisc `‖σ (z i)‖ ≤ D.M ^ 4`, then the `σ`-conjugate of `c` times the kernel has norm at
  most `exp D.x₁ * A * B`. -/
  norm_map_le {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ exp D.x₁ * A * B

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.ClassCount
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Explicit bound for the number of classes in the genus

This file gives a crude explicit bound `New.Space.card_stdClasses_le` for the number of classes
`New.StdClasses (New.stdLevel E n)` in the genus of the standard lattice. A class is determined
by the Gram matrix `G` of a short basis of its lattice and a rational approximation `X` of the
change of basis. Both `G` and `G X` have integral entries of bounded size, and such matrices are
counted.

## Main definitions and results

* `New.Space.card_stdClasses_le`: an explicit bound for the number of classes
  `New.StdClasses (New.stdLevel E n)`, for a CM field `E` with `f` infinite places and a natural
  number `N ≠ 0` in the different of `E`.
* `New.Space.stdClasses_eq_of_gram_eq`: two classes `g`, `g'` in `Γ \ G_f / K₀` are equal if
  there are `Y`, `Y'` in `GL n E` with the same Gram matrix such that `A' A⁻¹` has entries in
  `Ô E`, where `A = g.out⁻¹ Y` and `A' = g'.out⁻¹ Y'`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.stdLevel`: the subgroup `K₀ = G_f ∩ GL_n(Ô)`, the stabiliser of the standard lattice `Ô^n`.

## Relation to the literature

See `New.UpperBound.Size.Estimates` for related work.
-/

noncomputable section

section ClassCountBound

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.DoubleCoset _root_.Units _root_.NumberField.Units

/-- If the entries of `M` and `M'` have absolute values at most `a` and `b` under a complex
embedding `φ`, then those of `M M'` have absolute value at most `#n · a b`. -/
lemma New.Space.norm_map_mul_apply_le {E n : Type} [Field E] [Fintype n] (φ : E →+* ℂ)
    {M M' : Matrix n n E} {a b : ℝ}
    (hM : ∀ i j : n, ‖φ (M i j)‖ ≤ a) (hM' : ∀ i j : n, ‖φ (M' i j)‖ ≤ b) (i j : n) :
    ‖φ ((M * M') i j)‖ ≤ card n * (a * b) := calc
  ‖φ ((M * M') i j)‖ ≤ ∑ k, ‖φ (M i k)‖ * ‖φ (M' k j)‖ := by
    simpa [mul_apply] using norm_sum_le _ fun k ↦ φ (M i k) * φ (M' k j)
  _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ ↦
    mul_le_mul (hM i k) (hM' k j) (norm_nonneg _) ((norm_nonneg _).trans (hM i k))
  _ = card n * (a * b) := by simp

/-- Let `c = shortBasisConst E n N = 6 N (f #n)²`, with `f` the number of infinite places of `E`.
If at the infinite place `w` (with embedding `Φ w`) the entries of `Y` have size at most `c` and
those of `X` at most `(2 f)² N`, then the entries of `Yᴴ Y` and `Yᴴ Y X` have size at most `c³`. -/
lemma New.Space.norm_gram_apply_le_cube {E n : Type} [Field E] [CMType E] [Fintype n] {N : ℕ}
    [NeZero N] {Y X : Matrix n n E} {w : InfinitePlace E}
    (hY : ∀ i j : n, ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N)
    (hX : ∀ i j : n, ‖Φ w (X i j)‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N) (i j : n) :
    ‖Φ w ((Yᴴ * Y) i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
      ‖Φ w ((Yᴴ * Y * X) i j)‖ ≤ shortBasisConst E n N ^ 3 := by
  set c : ℕ := shortBasisConst E n N with hc
  have h_gram (i j : n) : ‖Φ w ((Yᴴ * Y) i j)‖ ≤ card n * (c * c) :=
    norm_map_mul_apply_le (Φ w) (fun i j ↦ by simpa using hY j i) hY i j
  have h_card : card n ≤ c := calc
    card n ≤ (Core.numInfPlaces E * card n) ^ 2 :=
      (Nat.le_mul_of_pos_left _ NeZero.one_le).trans (Nat.le_self_pow two_ne_zero _)
    _ ≤ c := Nat.le_mul_of_pos_left _ (by simp [NeZero.pos])
  constructor
  · calc ‖Φ w ((Yᴴ * Y) i j)‖
      _ ≤ c * (c * c) := (h_gram i j).trans (by gcongr)
      _ = c ^ 3 := by ring
  · calc ‖Φ w ((Yᴴ * Y * X) i j)‖
      _ ≤ card n * (card n * (c * c) * ((2 * Core.numInfPlaces E) ^ 2 * N)) :=
        norm_map_mul_apply_le (Φ w) h_gram hX i j
      -- Here `card n ^ 2 * (2 f) ^ 2 * N = 4 N (f * card n) ^ 2`, which is at most `c`.
      _ = (4 * N * (Core.numInfPlaces E * card n) ^ 2 : ℕ) * (c * c) := by
        push_cast
        ring
      _ ≤ c * (c * c) := by
        rw [hc, shortBasisConst]
        gcongr
        norm_num
      _ = c ^ 3 := by ring

/-- Let `g` be a finite adelic unitary matrix and `Y`, `Z` matrices over `E` such that `g Y` and
`g Z` have entries in the integral finite adeles `Ô E`. Then the entries of `Yᴴ Z` are algebraic
integers. -/
lemma New.Space.isIntegral_conjTranspose_mul_apply {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] (g : Gf E n) {Y Z : Matrix n n E}
    (hY : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Y.map (algebraMap E (𝔸f E))))
    (hZ : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Z.map (algebraMap E (𝔸f E)))) (i j : n) :
    IsIntegral ℤ ((Yᴴ * Z) i j) := by
  -- As `g` is unitary for the form `1`, we have `Yᴴ Z = (g Y)ᴴ (g Z)`.
  have h_int : IsIntMatrix (Ô E) ((Y.map (algebraMap E (𝔸f E)))ᴴ * (1 : Matrix n n (𝔸f E)) *
      Z.map (algebraMap E (𝔸f E))) := by
    rw [← U.gram_invariant g]
    exact (hY.conjTranspose.mul .one).mul hZ
  rw [← algebraMap_mem_Ô]
  simpa [mul_apply] using h_int i j

/-- Let `g`, `g'` be double cosets in `StdClasses K₀ = Γ \ G_f / K₀`, with representatives `g.out`,
`g'.out`, and let `Y`, `Y'` in `GL n E` have the same Gram matrix. Put `A = g.out⁻¹ Y` and
`A' = g'.out⁻¹ Y'`. If `A' A⁻¹` has entries in `Ô`, then `g' = g`. -/
lemma New.Space.stdClasses_eq_of_gram_eq {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {g g' : StdClasses (stdLevel E n)} {Y Y' : GL n E} {A A' : GL n (𝔸f E)}
    (hA : A = (g.out⁻¹ : Gf E n) * Y.map (algebraMap E (𝔸f E)))
    (hA' : A' = (g'.out⁻¹ : Gf E n) * Y'.map (algebraMap E (𝔸f E)))
    (h_gram : (Y' : Matrix n n E)ᴴ * Y' = (Y : Matrix n n E)ᴴ * Y)
    (h_int : IsIntMatrix (Ô E) (A' * A⁻¹).val) : g' = g := by
  -- `γ = Y Y'⁻¹` is a rational isometry, since the Gram matrices agree.
  have h_isom : Y * Y'⁻¹ ∈ U (stdSpace E n).J :=
    gram_mul_of_gram_eq rfl (gram_inv_of_gram_eq (by simpa using h_gram))
  let γ : Gf E n := (stdSpace E n).embFin ⟨Y * Y'⁻¹, h_isom⟩
  have hγ_mem : γ ∈ (stdSpace E n).Γf := ⟨_, rfl⟩
  -- We have `g.out = γ g'.out k` with `k = A' A⁻¹`.
  let k : Gf E n := (γ * g'.out)⁻¹ * g.out
  have hk_eq : (k : GL n (𝔸f E)) = A' * A⁻¹ := by simp [k, γ, hA, hA', mul_assoc]
  have hk_mem : k ∈ stdLevel E n := by rwa [mem_stdLevel, hk_eq]
  exact Quotient.out_equiv_out.1 (rel_iff.2 ⟨γ, hγ_mem, k, hk_mem, by simp [k, mul_assoc]⟩)

/-- Let `E` be a CM field with `f` infinite places, `N ≠ 0` a natural number in the different of
`E`, and `r = #n`. Then the set `StdClasses K₀` of double cosets `Γ \ G_f / K₀` has at most
`(1 + 2 c³) ^ (4 f r²)` elements, where `c = shortBasisConst E n N = 6 N (f r)²`. -/
lemma New.Space.card_stdClasses_le {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n] :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by
  -- To a class `g` attach a short basis `Y` of its lattice, the Gram matrix `G = Yᴴ Y` and a
  -- bounded rational matrix `X ≡ (g⁻¹ Y)⁻¹` modulo `Ô`. The pair `(G, G X)` has integral entries
  -- with conjugates of size at most `c ^ 3`, and it determines the class.
  let ι : E →+* 𝔸f E := algebraMap E (𝔸f E)
  have h_basis (g : StdClasses (stdLevel E n)) : ∃ Y : GL n E,
      IsIntMatrix (Ô E) (((g.out⁻¹ : Gf E n) : Matrix n n (𝔸f E)) * Y.val.map ι) ∧
        ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N :=
    exists_short_basis_stdSpace hN_different g.out
  choose Y hY_int hY_le using h_basis
  have h_near (y : 𝔸f E) : ∃ a : E, y - ι a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N := by
    simpa using exists_principal_near_of_mem_differentIdeal NeZero.out hN_different 0 y
  choose approx h_approx_int h_approx_le using h_near
  let A (g : StdClasses (stdLevel E n)) : GL n (𝔸f E) := (g.out⁻¹ : Gf E n) * (Y g).map ι
  let G (g : StdClasses (stdLevel E n)) : GL n E := star (Y g) * Y g
  let X (g : StdClasses (stdLevel E n)) : Matrix n n E := (A g)⁻¹.val.map approx
  -- Both `A g'` and `(A g)⁻¹ - X g` are integral.
  have hA_diff_int (g g' : StdClasses (stdLevel E n)) :
      IsIntMatrix (Ô E) ((A g' * (A g)⁻¹).val - (A g').val * (X g).map ι) := by
    rw [val_mul, ← mul_sub]
    exact (hY_int g').mul fun i j ↦ h_approx_int _
  have hAX (g : StdClasses (stdLevel E n)) : IsIntMatrix (Ô E) ((A g).val * (X g).map ι) := by
    simpa using IsIntMatrix.one.sub (hA_diff_int g g)
  have hYX (g : StdClasses (stdLevel E n)) : IsIntMatrix (Ô E)
      (((g.out⁻¹ : Gf E n) : Matrix n n (𝔸f E)) * (Y g * X g).map ι) := by
    simpa [Matrix.map_mul, ← mul_assoc, A] using hAX g
  -- The invariant of the class `g`: the entries of `G` (for `false`) and of `G X` (for `true`).
  let invariant (g : StdClasses (stdLevel E n)) : Bool × n × n → E :=
    fun (k, i, j) ↦ (bif k then G g * X g else G g : Matrix n n E) i j
  have h_invariant_int (g : StdClasses (stdLevel E n)) (k : Bool) (i j : n) :
      IsIntegral ℤ (invariant g (k, i, j)) := by
    cases k
    · exact isIntegral_conjTranspose_mul_apply _ (hY_int g) (hY_int g) i j
    · simpa [invariant, G, mul_assoc, star_eq_conjTranspose] using
        isIntegral_conjTranspose_mul_apply _ (hY_int g) (hYX g) i j
  have h_invariant_le (g : StdClasses (stdLevel E n)) (k : Bool) (i j : n) (w : InfinitePlace E) :
      ‖Φ w (invariant g (k, i, j))‖ ≤ shortBasisConst E n N ^ 3 := by
    obtain ⟨hG_le, hGX_le⟩ : ‖Φ w (G g i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
        ‖Φ w ((G g * X g) i j)‖ ≤ shortBasisConst E n N ^ 3 :=
      norm_gram_apply_le_cube (hY_le g (Φ w)) (fun i j ↦ h_approx_le _ w) i j
    cases k
    exacts [hG_le, hGX_le]
  have h_invariant_inj : Function.Injective invariant := by
    intro g' g h_eq
    have hG : (G g').val = G g := Matrix.ext fun i j ↦ congrFun h_eq (false, i, j)
    have hGX : G g' * X g' = G g * X g := Matrix.ext fun i j ↦ congrFun h_eq (true, i, j)
    have hX : X g' = X g := (G g).mul_right_inj.1 (by rw [← hGX, hG])
    -- `A g' (A g)⁻¹` is the sum of the integral `A g' (A g)⁻¹ - A g' X g` and `A g' X g'`.
    have h_int : IsIntMatrix (Ô E) (A g' * (A g)⁻¹).val := by
      simpa only [hX, sub_add_cancel] using (hA_diff_int g g').add (hAX g')
    exact stdClasses_eq_of_gram_eq rfl rfl hG h_int
  -- Count the integral vectors with `2 (card n)²` entries whose conjugates are at most `c ^ 3`.
  have h_card : (Set.univ : Set (StdClasses (stdLevel E n))).encard ≤
      ENNReal.ofReal ((1 + 2 * shortBasisConst E n N ^ 3) ^
        (card (Bool × n × n) * Core.numInfPlaces E * 2)) :=
    Filling.encard_le_of_isIntegral_norm_le invariant (by positivity)
      (fun g _ ⟨k, i, j⟩ ↦ ⟨h_invariant_int g k i j, h_invariant_le g k i j⟩)
      h_invariant_inj.injOn
  rw [← Set.ncard_univ, show 4 * Core.numInfPlaces E * card n ^ 2 =
    card (Bool × n × n) * Core.numInfPlaces E * 2 by simp [sq, mul_comm, mul_left_comm]]
  exact ENat.toNat_le_of_le_natCast (mod_cast h_card)

end ClassCountBound

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.Estimates
attribute [-instance] _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.localPrimeSum_eq_tsum`, `New.Data.primeSum_eq_sum_localPrimeSum`: the local sum at `p`
  as a sum over the powers of `p`, and the von Mangoldt sum `New.Data.primeSum` grouped prime by
  prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `New.Data.errorUnit`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, which contains `P.K = ℚ(√-d)` and has `D.f` infinite places.
* `New.Data.loss`: `f a (log b)² / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

section SizeEstimates

namespace New.Data

open _root_.GRHReadable.Nat _root_.Nat _root_.ArithmeticFunction _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.NumberField _root_.GRHReadable.New.Space _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup

variable {P : Parameters} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-! ### Class counts -/

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  -- The number of classes is at most the class number of the maximal level `K₀ = stdLevel` times
  -- the index of `K ∩ K₀` in `K₀`; both are bounded explicitly.
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel D.E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  have h_index : K.relIndex (stdLevel D.E n) ≤ G ^ (2 * f * r ^ 2) := calc
    _ ≤ (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) :=
      relIndex_le_of_le_left hK h_index_ne
    _ ≤ Ideal.absNorm (Ideal.span {(G : 𝓞 D.E)}) ^ Fintype.card n ^ 2 :=
      relIndex_principalLevel_le NeZero.out
    _ = G ^ (2 * f * Fintype.card n ^ 2) := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
        ← pow_mul]
    _ ≤ G ^ (2 * f * r ^ 2) := by
      gcongr
      exact NeZero.one_le
  -- Apply `Space.card_stdClasses_le` to the number `q₁ * d`, which lies in the different of `E`.
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  have h_class : Nat.card (StdClasses (stdLevel D.E n)) ≤ c ^ (4 * f * r ^ 2) := by
    refine (card_stdClasses_le P.conductor_mem_differentIdeal).trans ?_
    simp only [shortBasisConst, c, f, r]
    gcongr
    simp
  have h_log_c : 4 * f * (r : ℝ) ^ 2 * Real.log c ≤ D.x ^ 29 := by
    simpa only [r, c, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ ↑(Nat.card (StdClasses (stdLevel D.E n)) * K.relIndex (stdLevel D.E n)) := by
      -- Every class for `K` is a class for the maximal level times a coset of `K ∩ K₀` in `K₀`.
      grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel D.E n) K),
        card_prod, ← index, ← relIndex]
    _ ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := mod_cast mul_le_mul' h_class h_index
    _ = exp ((4 * f * r ^ 2 : ℕ) * Real.log c + (2 * f * r ^ 2 : ℕ) * Real.log G) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log (cast_pos.2 (NeZero.pos G))]
    _ ≤ exp (D.x ^ 29 * (1 + .log G)) := by
      push_cast
      grw [h_log_c, h_exponent, mul_add, mul_one]

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  -- `K` contains the principal level of `M * N`, which is `piM * piN` times its conjugate.
  have h_dvd : D.piM * D.piN ∣ ↑(D.M * D.N) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ exp (D.x ^ 29 * (1 + .log ↑(D.M * D.N))) := D.card_stdClasses_le_exp_mul_log _
      (by lia) ((principalLevel_le_of_dvd h_dvd).trans hK)
    _ ≤ exp (D.x ^ 30) := by simpa using D.le_of_hasLogBound

/-! ### The sum of the allowed losses -/

end New.Data

end SizeEstimates

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.FirstFactors
attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors: P_V along W_j and W^add, integrality and size

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for
the standard definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1
plus signs. This file writes P_V as a sum of products of a polynomial in X and a coordinate of
ζ(z), where X are the variables in the positive basis vectors of W_j and z those in W^add. Each
value of Υ is a double class sum of products of three theta kernels of definite spaces, and this
file bounds these kernels. By `New.Data.exists_isIntegralAndSmall_leftSideSeries`, for one constant
`c″ ≠ 0` the first factors φ″, the complex conjugates of c″Υ, are integral away from the norm of Q
and, if Q is empty, all their images under automorphisms of ℂ are small
(`New.Data.IsIntegralAndSmall`).

## Main definitions and results

* `New.Data.renameRowsCols_stackedDetProd_eq_sum`: P_V as a sum of products of a polynomial in X and
  a coordinate of ζ(z).
* `New.Data.exists_isIntegralAndSmall_leftSideSeries`: for 1 ≤ j ≤ m there is one c ≠ 0, independent
  of i, ϑ and h, such that every first factor y = conj (c · Υ) is integral and small in the sense of
  `New.Data.IsIntegralAndSmall`.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.
* `New.Data.stackedDetProdCoords`: the coordinates of the polynomial map ζ.
* `New.Data.leftSideSeries`: the series Υ, built from theta kernels of definite spaces.

## Relation to the literature

The first factors enter the comparison of twisted theta forms on U(W_j) with twist-free ones,
`New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` in
`New.OneLift.ComparisonOperator.ThreeExchanges`: for every twist, an explicit theta form times a
number is a twist-free function, and the squared modulus of the number is a constant independent of
the twist divided by a product of squared Hecke L-values and powers of norms of places. This file
proves that the first factors are integral off the conductor and small when untwisted. The rank one
case (the lift is a scalar of square modulus an L-value), twisting on a square block and integral
theta data are known in the literature. Related work: T. Yang, Theta liftings and Hecke L-functions,
1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner,
The Rallis inner product formula and p-adic L-functions, 2005.
-/

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Rows _root_.MvPolynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.ComplexConjugate _root_.Sum _root_.Fintype _root_.NeZero _root_.RingHom _root_.Real.RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- With `M = D.M`, the integer `ϑ.normQ * M ^ c` lies in the ideal of the modulus
`D.twistModulus ϑ c`: the `c`-th power of the product of the chosen places (the places
`D.chosenPlace` of the data) times the product of the places in `ϑ.Q`. -/
lemma normQ_mul_M_pow_mem_modulus {c : ℕ} :
    ↑(ϑ.normQ * D.M ^ c) ∈ (D.twistModulus ϑ c).ideal := by
  -- `D.M` lies in the product `(D.piM)` of the chosen places, and each norm `w.q` in `w`.
  have hM_mem : ↑D.M ∈ ∏ i, (D.chosenPlace i).1 := by
    rw [← span_piM D, mem_span_singleton]
    exact Dvd.intro _ D.piM_mul_star
  rw [TameChar.normQ, ← ϑ.Q.prod_coe_sort FinPlace.q, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  exact mul_mem_mul_rev (pow_mem_pow hM_mem c) (prod_mem_prod fun w _ ↦ absNorm_mem w.1.1)

/-- Let `i` be a class with its short basis, whose vectors are the rows of `D.shortRows i`, and let
`γ` be a rational unitary point that moves the representative of the class into the points integral
above `p`. Then the entries of `D.shortRows i * γᵀ` are `p`-integral under every embedding `σ`. -/
lemma norm_shortRows_mul_transpose_le_one (i : D.RowChoice) {p : ℕ} [Fact p.Prime]
    (σ : D.E →+* ℂ_[p]) {γ : U (stdSpace D.E D.FlatIndex).J}
    (hγ : (stdSpace D.E D.FlatIndex).embFin γ * i.classRep ∈ integralAbove D.FlatIndex p)
    (x z : D.FlatIndex) :
    ‖σ ((D.shortRows i * (γ : Matrix D.FlatIndex D.FlatIndex D.E)ᵀ) x z)‖ ≤ 1 := by
  -- With Y = `D.shortRows i`, the matrix γ Yᵀ = (γ g)(g⁻¹ Yᵀ) is a product of integral matrices.
  -- Here g is the representative of the class, and `Z` is g⁻¹ Yᵀ.
  let Z : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E) :=
    ((i.classRep⁻¹ : Gf D.E D.FlatIndex) : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E)) *
      (D.shortRows i)ᵀ.map (algebraMap D.E (𝔸f D.E))
  have hZ_int : IsIntMatrix (Ô D.E) Z :=
    (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.classRep).choose_spec.left
  have hZ_map : IsIntMatrix NormedField.valuation.integer (Z.map (adeleExtension σ)) :=
    fun a b ↦ norm_adeleExtension_le_one σ (hZ_int a b)
  have h_prod : IsIntMatrix NormedField.valuation.integer
      (((γ : Matrix D.FlatIndex D.FlatIndex D.E) * (D.shortRows i)ᵀ).map σ) := by
    simpa [Z, ← Matrix.map_mul, mul_assoc, Function.comp_def] using
      (adeleExtension_mem_intGL σ hγ).isIntMatrix.mul hZ_map
  have h_entry :
      ‖σ (((γ : Matrix D.FlatIndex D.FlatIndex D.E) * (D.shortRows i)ᵀ) z x)‖ ≤ 1 := h_prod z x
  simpa [Matrix.mul_apply, mul_comm] using h_entry

/-- Let `ϑ` be a tame character with set of places Q, let ϖ be the product of the chosen places, and
let `u`, `x` be matrices modulo ϖ² and ϖ²Q. The datum `addedDatum ϑ j u x` is `0` or a sum, over
GL_{3m}(O_E/ϖ²), of values of the additive character attached to `u`. For each `n` it has norm at
most one under all ring maps `ℂ → ℂ_[l]` with `l` a prime coprime to `n`
(`New.Seesaw.integralAway`). -/
lemma addedDatum_mem_integralAway {ϑ : D.TameChar} (j : D.LiftIndex)
    (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) (n : ℕ) :
    addedDatum ϑ j u x ∈ Seesaw.integralAway n := by
  -- The values of an additive character of a finite group are roots of unity.
  have h_char (y : Matrix (FirstFactorIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing) :
      traceChar u y ∈ Seesaw.integralAway n := fun l _ _ ι ↦
    ((ι.compAddChar _).norm_apply _).le
  rw [addedDatum]
  split
  · exact sum_mem fun g _ ↦ h_char _
  · exact zero_mem _

/-- Every conjugate of a value of `New.Data.addedDatum`, for a matrix `u` modulo ϖ², has absolute
value at most the order of GL over the residue ring of `D.untwistedModulus 2` (the modulus ϖ², ϖ
the product of the chosen places), the number of terms in the sum defining it. -/
lemma norm_map_addedDatum_le (j : D.LiftIndex)
    (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
      (σ : ℂ ≃+* ℂ)
    (x : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) :
    ‖σ (addedDatum ϑ j u x)‖ ≤ card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) := by
  -- The value is 0 or a sum, over this group, of values of an additive character.
  rw [addedDatum]
  split
  · simpa using! norm_sum_le_of_le univ fun _ _ ↦ ((σ.toRingHom.compAddChar _).norm_apply _).le
  · simp

/-- The ranks of the five spaces in the three kernels are at most the gap `Δ = D.gap`. -/
lemma card_le_gap (j : D.LiftIndex) :
    card (Fin D.m) ≤ D.gap ∧
    card D.CarrierIndex ≤ D.gap ∧
    card (Fin j) ≤ D.gap ∧
    card (FirstFactorIndex j) ≤ D.gap ∧
    card (AddedIndex j) ≤ D.gap := by
  have h_gap : 40 * D.k ≤ D.gap := mod_cast (D.le_of_hasLogBound : (40 * D.k : ℝ) ≤ D.gap)
  grind [card_sum, card_rowIndex, Fintype.card_fin]

/-- Duality for a vector `v` of homogeneous polynomials of degree `n`. Its coordinates are indexed
by the basis `WeylIndex N κ` of the Weyl module of GL_N whose diagram at each `τ : T` has `κ τ h`
columns of height `h`. The norm of a coordinate vector is the square root of `weylNormSq`, its
squared norm for the positive definite Hermitian form of the Gram matrix. Let `σ` be a ring
automorphism of ℂ. Suppose that the `σ`-conjugates of the values of `v` on a set `S` have norm at
most `B`. Suppose also that a linear form `θ` has `‖σ (θ Q)‖ ≤ C` for every homogeneous `Q` of
degree `n` with `‖σ (Q z)‖ ≤ B` on `S`. Then the `σ`-conjugate of `θ ∘ v` has norm at most `C`. -/
lemma sqrt_weylNormSq_comp_le_of_eval_le {T N ι : Type} [Fintype T] [DecidableEq T] [Fintype N]
    [DecidableEq N] {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ) (θ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    {v : WeylIndex N κ → MvPolynomial ι ℂ} {n : ℕ} {S : Set (ι → ℂ)} {B C : ℝ}
    (hv_hom : ∀ l : WeylIndex N κ, (v l).IsHomogeneous n)
    (hv_le : ∀ z ∈ S, √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    (hθ : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous n → (∀ z ∈ S, ‖σ (Q.eval z)‖ ≤ B) →
      ‖σ (θ Q)‖ ≤ C) :
    √(weylNormSq (σ ∘ θ ∘ v)) ≤ C := by
  -- Test against a functional f of norm at most one, and apply `hθ` to Q = ∑ f l • v l.
  refine sqrt_weylNormSq_le_of_dual σ fun f hf ↦ ?_
  have hQ_hom : (∑ l, f l • v l).IsHomogeneous n :=
    (homogeneousSubmodule ι ℂ n).sum_mem fun l _ ↦ Submodule.smul_mem _ (f l) (hv_hom l)
  have hQ_le (z : ι → ℂ) (hz : z ∈ S) : ‖σ ((∑ l, f l • v l).eval z)‖ ≤ B := by
    simpa [dotProduct] using (hf (eval z ∘ v)).trans (hv_le z hz)
  simpa [dotProduct] using hθ _ hQ_hom hQ_le

/-- Let `ϑ` be a tame character and χ′ = χ^j ϑ, where χ = `D.chiM` is the fixed character of U(1)(𝔸)
of weight `0` and tame part `D.chiMLocal`. Take the theta kernel of the standard definite spaces
(E^m, E^{3m}) with characters χ′ and `1`, unit modulus, datum `1` and polynomial `1`, and a constant
`c` that normalises such kernels. For every prime `p` with an embedding `ιₚ : ℂ → ℂ_[p]`, the image
of `c` times the kernel has norm at most one at all finite adelic points `v`, `w`. -/
lemma norm_mul_modKernelStdSpace_twistedChiMPow_le_one {ϑ : D.TameChar} {j : D.LiftIndex} {c : ℂ}
    (hc : IsModKernelScale (Fin D.m) D.CarrierIndex D 0 c) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v) w)‖ ≤ 1 := by
  -- Move v and w into the integral points; the kernel does not change, as the polynomial is 1 and
  -- both characters have weight 0.
  obtain ⟨γv, hγv, -⟩ := exists_mul_mem_integralAbove p v 1 (stdSpace D.E (Fin D.m))
  obtain ⟨γw, hγw, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace D.E D.CarrierIndex)
  have h_char := twistedChiMPow_hasWeight ϑ j
  have h_inv : modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E)
      1 1 (1, (stdSpace D.E (Fin D.m)).embFin γv * v)
        ((stdSpace D.E D.CarrierIndex).embFin γw * w) =
      modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
        (1, v) w := by
    simp [modKernelStdSpace_embFin_mul h_char .one]
  rw [← h_inv]
  exact hc.norm_le_one (q := 1) h_char .one Submodule.mem_top (by simp) (isHomogeneous_one _ _)
    p.coprime_one_right hγv hγw (one_mem _)

/-- Take the theta kernel `modKernelStdSpace` of (E^j, V″), with V″ the standard definite space on
the index set `FirstFactorIndex j`, for the characters `1` and `b`, a datum `Ψ` modulo `𝔪` and the
polynomial `1`. Let `c` be a constant that normalises such kernels. Let `b` have weight `e` at the
infinite places `D.Φ` and tame part `ψ`, a character of the residue field `ResField w` at each
finite place `w`. Let `𝔪` contain `q * D.M ^ 2`, with `D.M` the integer `M` of the data. Let the
values of `Ψ` have norm at most one under all ring maps `ℂ → ℂ_[l]` with `l` a prime coprime to `q`.
Let `p` be a prime coprime to `q`, and let `h` lie in `Gf D.E (FirstFactorIndex j)`, the finite
adelic unitary group of V″. Then the image under `ιₚ : ℂ → ℂ_[p]` of `c` times the kernel at `1` and
`h` has norm at most one. -/
lemma norm_mul_modKernelStdSpace_one_le_one {j : D.LiftIndex} {c : ℂ}
    (hc : IsModKernelScale (Fin j) (FirstFactorIndex j) D 0 c) {b : AutChar D.E} {e : D.Φ → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (hb : b.HasWeight e ψ) {q : ℕ}
    {𝔪 : Modulus D.E} (h𝔪 : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    {Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) (h : Gf D.E (FirstFactorIndex j)) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 (1, 1) h)‖ ≤ 1 := by
  -- Move h into the integral points; the kernel does not change, as the polynomial and the first
  -- character are 1.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace D.E (FirstFactorIndex j))
  have h_inv : modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 1
      ((stdSpace D.E (FirstFactorIndex j)).embFin γ * h) =
      modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 1 h := by
    simpa [Prod.mk_one_one] using modKernelStdSpace_embFin_mul .one hb 𝔪 Ψ 1 1 γ 1 h
  simpa [h_inv, Prod.mk_one_one] using
    hc.norm_le_one .one hb h𝔪 hΨ (isHomogeneous_one _ _) hp (one_mem _) hγ (one_mem _)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.MarkedPrimes
attribute [-instance] _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- The properties of the orbits of the place named by `-p` that hold at an exceptional prime `p`.
Write `o₀ = D.o₀ p` for the order of `-p` modulo `q₀`, `o` for the order of the place named by `-p`,
`r = D.ceilLogLifts p` for the least number with `m ≤ p ^ r`, `l₀` for the least power of `3` above
`27 s`, where `2 ^ s = m ^ 22`, and `w_τ` for the prime above `p` induced by the infinite place
`τ`. -/
structure HasExceptionalOrbits (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop where
  /-- `o₀` is odd. -/
  odd_o₀ : Odd (D.o₀ p)
  /-- `o₀ ≤ r`. -/
  o₀_le_ceilLogLifts : D.o₀ p ≤ D.ceilLogLifts p
  /-- `r ≤ l₀`. -/
  ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp
  /-- `m` divides `o`. -/
  m_dvd_orderOf : D.m ∣ orderOf (D.placeOfInt (-p))
  /-- Each `w_τ` has norm `p ^ o`. -/
  q_inducedPlace : ∀ τ : D.Φ, (D.inducedPlace τ).q = p ^ orderOf (D.placeOfInt (-p))
  /-- For odd `e`, the place `(-p ^ e) τ` induces the conjugate of `w_τ`. -/
  inducedPlace_neg_pow_mul : ∀ τ : D.Φ, ∀ e : ℕ, Odd e →
    D.inducedPlace (D.placeOfInt (-p ^ e) * τ) = star (D.inducedPlace τ)
  /-- The conjugate of `w_τ` differs from `w_τ`. -/
  star_ne : ∀ τ : D.Φ, star (D.inducedPlace τ) ≠ D.inducedPlace τ
  /-- The places that induce `w_τ` or its conjugate are the `(-p) ^ i τ`. -/
  eq_or_star_iff : ∀ σ τ : D.Φ,
    D.inducedPlace σ = D.inducedPlace τ ∨ D.inducedPlace σ = star (D.inducedPlace τ) ↔
      ∃ i : ℕ, σ = D.placeOfInt (-p) ^ i * τ

/-! ### Properties of marked sets -/

/-! ### Collisions and full marks -/

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainValuation
attribute [-instance] _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file proves that the value of a chain of theta lifts is a sum over classes. It deduces a
general p-adic gauge bound for the chain. It then gives gauge and norm bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `New.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `New.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.chainCombination_eq_sum`: take a chain that is jointly invariant for the kernels
  `D.liftKernel ϑ`. Its value at `g D.m` is a sum over tuples of classes for the levels
  `D.levelX j`, `j < D.m`, and over the tuples x in the support of Ψ. The terms are the kernel
  products times Ψ x.
* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `New.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

namespace New.Data

/-!
## Standard data at p and the chain value as a sum over classes

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- A place of E above a prime p ≠ N does not lie above N, and its conjugate does not divide π. -/
lemma natCast_notMem_and_star_notMem_piNPlaces_of_ne (hp : p ≠ D.N) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    ↑D.N ∉ w.asIdeal ∧ star w ∉ D.piNPlaces := by
  -- A place of `piNPlaces` contains `N`, and `N` is fixed by conjugation.
  suffices hN : ↑D.N ∉ w.asIdeal from
    ⟨hN, fun h ↦ hN (by simpa using D.isSplitLevel_piNPlaces.natCast_level_mem _ h)⟩
  simp [w.natCast_mem_iff_dvd hw, Nat.prime_dvd_prime_iff_eq, Fact.out, hp]

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`New.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

end New.Data

/-! ## Gauge and norm bounds for the restriction of forms -/

/-! ## Values of source forms -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainDatumExpansion
attribute [-instance] _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`); this serves for sums of norms and for the
primes `p ≠ N`. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`); this serves for `p = N`.

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `D.gluedDoubleLiftDatum v i`: the gluing, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `plainTensor Ψ`, `gluedTensor Ψ`: the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ`, `IsWeakChainDatum ϑ Ψ`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

/-- The index set of the gluing: for each of the `ϱ + 1 = m / 2` double lifts, a vector on the
middle space `X_{2 i + 1}` modulo `N` at each place `w ∣ π`. -/
abbrev GluingClasses : Type :=
  ∀ i : Fin (D.ϱ + 1), D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.RowChain
attribute [-instance] _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Units

/-- The number, from 0 to j, of the block containing an index: 0 on R and l on the l-th copy of
T. -/
def New.blockNumber {R T : Type} : ∀ j : ℕ, BlockIndex R T j → Fin (j + 1)
  | 0 => 0
  | j + 1 => castSucc ∘ blockNumber j ⊕ᵥ fun _ ↦ last (j + 1)

namespace New.Data

variable {P : Parameters} {D : Data P}

instance instNonemptyY (j : ℕ) : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

/-- The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w
over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block
upper triangular at the places of Q (the right summand). -/
def lastResidueLevel (ϑ : D.TameChar) :
    Subgroup
      (∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
        GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  Subgroup.pi Set.univ fun
    | Sum.inl _ => ⊥
    | Sum.inr _ => parabolic (blockNumber D.m)

/-- A family lies in `New.Data.lastResidueLevel` if and only if it is 1 at the chosen places above
p₀, p₁ and block upper triangular at the places of Q. -/
lemma mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m} :
    g ∈ lastResidueLevel ϑ ↔
      (∀ x : (D.levelPlaces ϑ).ChosenIndex, g (Sum.inl x) = 1) ∧
      ∀ x : (D.levelPlaces ϑ).TwistIndex, g (Sum.inr x) ∈ parabolic (blockNumber D.m) := by
  simp only [lastResidueLevel, Subgroup.mem_pi, Set.mem_univ, forall_const, Sum.forall,
    Subgroup.mem_bot]

/-- A family in `New.Data.lastResidueLevel` is 1 at the chosen places above p₀, p₁. -/
lemma eq_one_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ) (x : (D.levelPlaces ϑ).ChosenIndex) :
    g (Sum.inl x) = 1 :=
  ((mem_lastResidueLevel ϑ).mp hg).left x

/-- For a tame character ϑ, the component of a family in `New.Data.lastResidueLevel` at any level
place (a chosen place above p₀, p₁ or a place of the modulus Q of ϑ) is block upper triangular for
the blocks `New.blockNumber` of Y_m. -/
lemma mem_parabolic_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ)
    (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
    g x ∈ parabolic (blockNumber D.m) := by
  obtain ⟨h_one, h_tri⟩ := (mem_lastResidueLevel ϑ).mp hg
  cases x with
  | inl x =>
    rw [h_one x]
    exact one_mem _
  | inr x => exact h_tri x

/-- The level J_m on the last space Y_m of the chain: the elements of K₀ = `New.stdLevel` that are 1
modulo the chosen places above p₀, p₁ and block upper triangular modulo each place of Q. -/
abbrev lastLevel (ϑ : D.TameChar) : Subgroup (Gf D.E (D.Y D.m)) :=
  levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)

/-- The determinants of the diagonal blocks of the upper left corner of a matrix on `j + 2` blocks
are those of its first `j + 1` diagonal blocks. -/
lemma det_toSquareBlock_toBlocks₁₁ (j : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R) (l : Fin (j + 1)) :
    (M.toBlocks₁₁.toSquareBlock (blockNumber j) l).det =
      (M.toSquareBlock (blockNumber (j + 1)) l.castSucc).det := by
  let σ : {a : D.Y j // blockNumber j a = l} ≃ {a // blockNumber (j + 1) a = l.castSucc} :=
    .trans (.ofInjective _ (Sum.inl_injective.comp Subtype.val_injective))
      (.subtypeEquivRight (by simp! [eq_comm]))
  exact det_submatrix_equiv_self σ (M.toSquareBlock (blockNumber (j + 1)) l.castSucc)

/-- The determinant of a block upper triangular matrix on `j + 2` blocks is that of its upper left
corner times that of its last diagonal block. -/
lemma det_eq_det_toBlocks₁₁_mul (j : ℕ) {R : Type*} [CommRing R]
    {M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R} (hM : M.BlockTriangular (blockNumber (j + 1))) :
    M.det = M.toBlocks₁₁.det * (M.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det := by
  have h_corner : M.toBlocks₁₁.BlockTriangular (blockNumber j) :=
    fun a b hab ↦ hM (castSucc_lt_castSucc_iff.2 hab)
  simp [hM.det_fintype, prod_univ_castSucc, h_corner.det_fintype, det_toSquareBlock_toBlocks₁₁]

/-- The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over
all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block
l + 1 of the component k_w (`New.blockHom`) and ψ_l = `New.Data.chainTamePart` ϑ l is the tame
character of lift l + 1. The chain of compositions reads from the right: component at w, block,
determinant, character. -/
def lastLevelChar (ϑ : D.TameChar) : lastResidueLevel ϑ →* ℂ :=
  ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
    (chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)).toMonoidHom.comp
      (detMonoidHom.comp
        ((coeHom _).comp
          ((blockHom (blockNumber D.m) l.succ).comp
            ((Pi.evalMonoidHom _ x).restrict fun _ hg ↦
              mem_parabolic_of_mem_lastResidueLevel ϑ hg x))))

end New.Data

end RowChain

end
end GRHReadable
end


