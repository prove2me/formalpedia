-- Prove2me | Definitions.hex_cf.hex_28.Def_GRHReadableT037
-- name    : GRHReadableT037
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:16:29.926941+00:00
-- url     : https://prove2.me/theorems/cf2891a6-42d0-54eb-a182-5429a0908822
-- title:
--   Definitions bundle GRHReadableT037 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 89 declarations of that development: 6 definitions, 1 inductive type or structure, 3 instances and 79 theorems. The definitions and types are `GRHReadable.New.Exchange.IntegralFrame`, `GRHReadable.New.Floors.weylRatio`, `GRHReadable.New.Fock.realBoxProd`, `GRHReadable.New.HasIntegralConductor`, `GRHReadable.New.LeGramFibre`, `GRHReadable.New.Period.IsCrystalline`, `GRHReadable.New.subtypeInsertEquiv`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.IdeleModulus`, `Lib.Adelic.Adeles.LocalFactors`, `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.Adelic.Unitary.Defs`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Adelic.Witt.SmoothWitt`, `Lib.Adelic.Witt.WittTheorem`, `Lib.ClassField.Places.TameInertia`, `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.DiscreteSeries.Bruhat.QuadricBlocks`, `Lib.DiscreteSeries.Haar.GramFibre`, `Lib.General.Measure.QuadricDisintegration`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.PeriodRings.DeRhamPeriods`, `Lib.SiegelWeil.Tower.PrincipalIdeles`, `Lib.Weil.Construction.FiniteMultiplier`, `Lib.Weil.Fock.Basic`, `Lib.Weil.Fock.WeightedNorms`, `Lib.Weil.MixedModel.FockSections`, `Lib.Weil.TameGaussSum`, `New.Spanning.Frames.Lengths`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026` and `GRHReadableT028` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT052`, `GRHReadableT053` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_fb.hex_02.Def_GRHReadableT028

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

This file defines unitary groups over the adeles of a CM field `E`, with signs `s` at the infinite
places. `New.Gf` is the finite adelic unitary group of the identity form, `New.stdLevel` is its
integral subgroup K_0, and `New.G` is the product G_∞ × G_f. A level is an open subgroup of K_0.
Given a CM type of `E` (`CMType E`, which fixes a complex embedding at each infinite place), a
hermitian space with a point is a form J over E together with an adelic matrix x such that xᴴJx is
diag(s) at the infinite places and 1 at the finite ones; it yields a rational subgroup and a
lattice. The mass is defined for the standard space, where J = 1 and x = 1.

Notions from earlier files:
* `𝔸 E`, `𝔸f E`: the adeles of `E` and its finite adeles; `Ô E`: the integral finite adeles;
  `toAdele : E →+* 𝔸 E` is the embedding of E in its adeles.
* `LocField w`, `LocInt w`: the completion E_w at a finite place w and its ring of integers;
  `evalAt w` takes a finite adele to its component at w.
* `U J`: the group of invertible matrices g with gᴴJg = J.
* `intGL n O`: the matrices in GL_n(R) that, with their inverses, have entries in the subring O;
  `congruenceGL M e`: those of them whose rows e(i) are congruent to rows of 1 modulo M.
* `star w`: the complex conjugate of a finite place w; w is split (`IsSplit`) if `star w ≠ w`.
  `star` on finite adeles is complex conjugation, and `conjLoc h : E_u →+* E_w` is the map it
  induces when `star u = w`.

## Main definitions and results

* `New.Gf`: the finite adelic unitary group G_f.
* `New.G`: the adelic unitary group G = G_∞ × G_f.
* `New.mass`: the mass of the genus of O_E^l.

## Relation to the literature

Known; see `Lib.Adelic.Unitary.WeakApproximation` and `Lib.Adelic.Witt.IwasawaDecomposition` for
sources.
-/

noncomputable section

section SpaceDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

/-! ### The local and adelic groups -/

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

instance instCompactSpaceSubtypeGfMemSubgroupOfIsLevel [h : IsLevel K] : CompactSpace K := isCompact_iff_compactSpace.1 h.isCompact

end

attribute [local simp] G.adeleMatrix

/-! ### Hermitian spaces with a point -/

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasGaussianIntegralMatrixHMulRealCastCardSumUniv _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-! ### The module of a finite idele -/

/-! ### The generalised index as the inverse of the module -/

/-! ### Linear maps and Haar measure -/

/-- For a finite index type n, a in GL_n(𝔸) and b in GL_1(𝔸), the map x ↦ axb on n×1 adelic matrices
pushes the standard measure forward to |det(b)^n det a|⁻¹ times itself, with |·| the module of an
idele. -/
lemma volume_map_mul_mul_adele (a : GL n (𝔸 E)) (b : GL Unit (𝔸 E)) :
    volume.map (fun x : Matrix n Unit (𝔸 E) ↦ a.val * x * b.val) =
      ENNReal.ofReal (ideleAbs (b.det ^ card n * a.det))⁻¹ • volume := by
  -- Vectorising turns `x ↦ a * x * b` into multiplication by the Kronecker product `bᵀ ⊗ a`,
  -- whose determinant is `b.det ^ card n * a.det`.
  let vecEquiv : Matrix n Unit (𝔸 E) ≃ₜ+ (Unit × n → 𝔸 E) :=
    { toFun := vec, invFun y i j := y (j, i), map_add' := vec_add }
  let c : GL (Unit × n) (𝔸 E) := kroneckerGL (transposeGL b) a
  have det_eq : c.det = b.det ^ card n * a.det :=
    Units.ext (by simp [c, kroneckerGL, det_kronecker])
  have h_semiconj (x : Matrix n Unit (𝔸 E)) : vecEquiv (a.val * x * b.val) = c.val *ᵥ vecEquiv x :=
    (kronecker_mulVec_vec a.val x b.valᵀ).symm
  rw [← det_eq]
  exact map_addHaar_eq_smul_of_semiconj _ vecEquiv h_semiconj (by fun_prop)
    (volume_map_mulVec_adele c)

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

namespace New

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

omit [DecidableEq n] in
lemma HasLeftInv.injective_mulVec (hX : HasLeftInv X) : X.mulVec.Injective :=
  let ⟨L, (hL : L * X = 1)⟩ := hX
  Function.LeftInverse.injective (g := L.mulVec) fun x ↦ by simp [hL]

end Witt

end New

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
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal levels and levels defined by reductions in the finite adelic unitary group

Let G_f = `New.Gf` be the finite adelic unitary group of the CM field E. Let Ô = `New.Ô` be the
integral finite adeles of E. Let K₀ = `New.stdLevel` be the elements of G_f lying in GL_n(Ô). This
file studies open subgroups (levels) of K₀ of two kinds. The first is the principal level of a
nonzero integer a of E. It consists of the g in K₀ with all entries of g - 1 in aÔ. The second is
the level `New.levelOf w H` of the elements whose reductions at a family of places w_i lie in a
subgroup H. If the places are finitely many, distinct, and none is conjugate to any w_j, then
reduction is onto the product. For a character χ of H, the vectors on which this level acts through
reduction and χ carry an action of the groups that normalise H and fix χ.

## Main definitions and results

* `New.exists_congruenceGL_subset`: every neighbourhood of `1` in `GL n` of the finite adeles
  contains a principal congruence subgroup of integer level. Here `New.Ô` is the ring of integral
  finite adeles, and `New.congruenceGL I id` is the group of matrices in `GL n` of it that are `1`
  modulo `I`.
* `New.principalLevel`, `New.isOpen_principalLevel`: the principal level of an integer a, open for
  a ≠ 0.
* `New.levelOf`: the k in K₀ whose reductions at a family of places w_i lie in a subgroup H of ∏
  GL_n(k_{w_i}); it is open for a finite family (`New.isOpen_levelOf`).
* `New.exists_reduceFamily_eq`, `New.relIndex_levelOf`: if the w_i are finitely many, distinct, and
  none is conjugate to a w_j, reduction is onto the product and the level has index [∏ GL_n : H].
* `New.relIndex_principalLevel_le`: the index of the principal level of `a ≠ 0` is at most
  `N(a) ^ (n ^ 2)`, where `N(a)` is the norm of `a`.
* `New.levelRep`: a group that normalises `H` and fixes `χ` acts on the vectors on which the level
  `New.levelOf w H` acts through reduction and `χ`.

Notions from other files:
* `New.Gf.atPlace`, `New.stdLevel.reduceAt`: The component at w of an element of G_f, and the
  reduction modulo w of an element of K₀. Elements of `trivialOn n P` have component 1 at each place
  in P.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.levelSpace`: The vectors v with π(k)v = χ(k)v for all k in the level.

## Relation to the literature

Known result: Congruence subgroups and level structures of adelic groups. Here levels are preimages
of subgroups of the reductions at a family of places, or principal levels of a global modulus, in
the unitary group of the identity form. Source: V. Platonov, A. Rapinchuk, Algebraic groups and
number theory, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.
-/

noncomputable section

/-! ## Principal congruence subgroups in adelic GL_n -/

namespace New

/-!
## Reduction at places, principal levels and levels defined by reductions

`star w` is the complex conjugate place; `New.ofSplitPlace` puts a matrix of GL_n(E_w) into G_f at a
place w ≠ `star w`, with component 1 away from w and `star w`.
-/

/-! ### Levels cut out by reductions at a family of places -/

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

/-!
## Action on vectors of a level through lifts

* `New.liftResidue`: a chosen lift of an element of the product, supported at the `w i` and their
  conjugates.
* `New.apply_liftResidue_eq`: on vectors of level `levelOf w H` and character `χ` composed with
  reduction, all lifts act alike.
-/

section FiniteGroupAction

variable {n ι A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  [NumberField.IsCMField E] {w : ι → FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (Gf E n) W} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))} {χ : H →* A}

variable [Finite ι] [IsConjApart w] (s : ∀ i : ι, GL n (ResField (w i)))

attribute [local grind] _root_.GRHReadable.New.liftResidue
lemma liftResidue_mem_supportedOn : (liftResidue s).val ∈ Gf.supportedOn n (Set.range w) :=
  (exists_reduceFamily_eq s).choose_spec.1

end FiniteGroupAction

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.LocalFactors
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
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

/-! ## Natural numbers of valuation one -/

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

/-- Let `ψ γ` be a family of functions on `X` that is locally constant jointly in the parameter `γ`
and the point. On a compact set `K`, the functions `ψ γ` agree with `ψ k` for `γ` near `k`. -/
lemma eventually_eqOn_of_isLocallyConstant_uncurry {ψ : Γ → X → Z}
    (hψ : IsLocallyConstant ψ.uncurry) {K : Set X} (hK : IsCompact K) (k : Γ) :
    ∀ᶠ γ : Γ in nhds k, ∀ x ∈ K, ψ γ x = ψ k x := by
  refine hK.eventually_forall_of_forall_eventually fun x _ ↦ ?_
  have hψ_k : IsLocallyConstant fun z : Γ × X ↦ ψ k z.2 :=
    hψ.comp_continuous (f := fun z : Γ × X ↦ (k, z.2)) (by fun_prop)
  filter_upwards [hψ.eventually_eq (k, x), hψ_k.eventually_eq (k, x)] with z h_left h_right using
    h_left.trans h_right.symm

/-- The pointwise integral of a locally constant family of functions over a compact space, for a
finite measure, lies in every subspace `P` that contains all members of the family. -/
lemma integral_mem_of_isLocallyConstant [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → Z → ℂ} (hf : IsLocallyConstant f)
    {P : Submodule ℂ (Z → ℂ)} (h_mem : ∀ g : Y, f g ∈ P) :
    (fun z : Z ↦ ∫ g : Y, f g z ∂μ) ∈ P := by
  classical
  -- `f` takes finitely many values `v`, all in `P`. The integral is their sum, with `v` weighted
  -- by the measure of the set where `f = v`.
  let T : Finset (Z → ℂ) := hf.range_finite.toFinset
  have h_meas (v : Z → ℂ) : MeasurableSet (f ⁻¹' {v}) := (hf _).measurableSet
  have integral_eq : (fun z : Z ↦ ∫ g, f g z ∂μ) = ∑ v ∈ T, μ.real (f ⁻¹' {v}) • v := by
    ext z
    calc ∫ g, f g z ∂μ = ∫ g, ∑ v ∈ T, (f ⁻¹' {v}).indicator (fun _ ↦ v z) g ∂μ := by
          simp [T, Set.indicator]
      _ = (∑ v ∈ T, μ.real (f ⁻¹' {v}) • v) z := by
        rw [integral_finsetSum _ fun v _ ↦ (integrable_const _).indicator (h_meas v)]
        simp [integral_indicator_const, h_meas]
  have hT : ∀ v ∈ T, v ∈ P := by simpa [T] using h_mem
  rw [integral_eq]
  exact P.sum_mem fun v hv ↦ P.smul_of_tower_mem _ (hT v hv)

/-! ### Semilocal fields and their characters -/

variable {F : Type} [V : SemilocalField F] (χ : MulChar F ℂ)

open _root_.GRHReadable.New.SemilocalField

attribute [instance] TameLocalChar.commRing

lemma isIntegralUnit_iff_isUnit {u : V.O} : IsIntegralUnit u.val ↔ IsUnit u := by
  simp [isUnit_iff_exists_inv', Subtype.ext_iff]

/-- The additive character ψ is continuous and has conductor O: ψ is trivial on tO exactly when t
lies in O. -/
def HasIntegralConductor (ψ : AddChar F ℂ) : Prop :=
  Continuous ψ ∧ ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O

end New

end LocalDefs

/-!
## Finite products of completions

For a finite set `P` of finite places of a number field `E`, the product `New.LocProd` of the
completions `New.LocField` at `P` satisfies the conditions `New.SemilocalField`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

/-- Let `J''` be the block diagonal sum of `J` and `J'` with `J` invertible. An element `g` of the
unitary group `U J''` is `diag(1, a)` with `a` in `U J'` if and only if its first block of columns
is that of the identity matrix. Here `U.sum h` is the map `(a, b) ↦ diag(a, b)`. -/
lemma U.mem_range_sum_right {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R} {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'')
    {g : U J''} (hJ : IsUnit J) :
    (∃ a : U J', sum h (1, a) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₁ = fromRows 1 0 := by
  subst h
  refine ⟨?_, fun h_cols ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [sum, ← fromCols_fromRows_eq_fromBlocks]
  -- For `g = (1 B; 0 D)`, an off-diagonal block of `gᴴ J'' g = J''` says `J B = 0`, so `B = 0`.
  obtain ⟨A, B, C, D, hg⟩ : ∃ A B C D, g.val.val = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨rfl, rfl⟩ : A = 1 ∧ C = 0 := by
    simpa [hg, ← fromCols_fromRows_eq_fromBlocks, fromRows_ext_iff] using h_cols
  obtain ⟨hB, -, hD⟩ : J * B = 0 ∧ Bᴴ * J = 0 ∧ Bᴴ * J * B + Dᴴ * J' * D = J' := by
    simpa [hg, fromBlocks_conjTranspose, fromBlocks_multiply] using mem_U.1 g.property
  obtain rfl : B = 0 := by
    rw [← nonsing_inv_mul_cancel_left J B ((isUnit_iff_isUnit_det _).1 hJ), hB, Matrix.mul_zero]
  lift D to GL m R using by simpa [hg] using g.val.isUnit
  exact ⟨⟨D, mem_U.2 (by simpa using hD)⟩, Subtype.ext (Units.ext (by simp [sum, hg]))⟩

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

/-! ### Sums, relabelling and moves -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- A block diagonal pair is a rational point of the sum of two spaces if and only if each
component is a rational point of its space. -/
lemma sum_mem_Gamma {g : G E s × G E t} : G.sum g ∈ (V.sum W).Γ ↔ g.1 ∈ V.Γ ∧ g.2 ∈ W.Γ := by
  simp [sum, blockGL, fromBlocks_multiply]

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.SmoothWitt
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Smooth families of isometries that carry an isotropic vector to its neighbours

Let `x₀` and `y₀` be isotropic vectors of a hermitian space over `ℂ` that are not orthogonal.
Elements of the unitary group that depend smoothly on `x` carry `y₀` to `x` for isotropic `x` near
`x₀` (they are built as quasi-reflections). For a form given by signs, each such element, composed
with the inverse of the one at `x₀`, carries `x₀` itself to `x`.

The notions used in the statements:
* `U J` is the unitary group of a matrix `J`: the invertible `g` with `gᴴ * J * g = J`.
* `signMatrix ε` is the diagonal matrix of the signs `ε i`, and `USign ε = U (signMatrix ε)`.

## Relation to the literature

Known result: Witt's extension theorem for hermitian forms, here in a smooth local form for
isotropic vectors. See also `Lib.Adelic.Witt.IwasawaDecomposition`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ContDiff _root_.Matrix.Norms.Elementwise _root_.Filter

variable {m : Type} [Fintype m] [DecidableEq m]

/-- For every neighbourhood `N` of `x₀` in a finite-dimensional real normed space there is a
smooth map of the whole space into `N` that is the identity near `x₀`. -/
lemma exists_contDiff_mem_eventually_eq_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x₀ : X} {N : Set X} (hN : N ∈ nhds x₀) :
    ∃ ρ : X → X, ContDiff ℝ ∞ ρ ∧ (∀ x : X, ρ x ∈ N) ∧ ∀ᶠ x : X in nhds x₀, ρ x = x := by
  obtain ⟨r, hr, h_ball⟩ := Metric.mem_nhds_iff.1 hN
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x ↦ x₀ + b x • (x - x₀), ?_, fun x ↦ h_ball ?_, ?_⟩
  · exact contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg b.nonneg]
    rcases lt_or_ge ‖x - x₀‖ r with h_near | h_far
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt h_near
    · rwa [b.zero_of_le_dist (h_far.trans_eq (dist_eq_norm x x₀).symm), zero_mul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]

/-- Let `J` be an invertible hermitian matrix, and let `x₀` and `y₀` be isotropic and not
orthogonal for the form `(v, w) ↦ star v ⬝ᵥ J *ᵥ w`. There are elements `k x` of the unitary
group `U J` of this form, smooth in `x`, with `k x *ᵥ y₀ = x` for all isotropic `x` near `x₀`. -/
lemma exists_contDiff_carrying_isotropic {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {x₀ y₀ : m → ℂ} (hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ = 0) (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0)
    (h_pair : star x₀ ⬝ᵥ J *ᵥ y₀ ≠ 0) :
    ∃ k : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ y₀ = x := by
  -- The quasi-reflection along `y₀ - x` with denominator `σ x` is defined where `σ x ≠ 0`;
  -- compose it with a smooth map into that set that is the identity near `x₀`.
  let σ (x : m → ℂ) : ℂ := star x ⬝ᵥ J *ᵥ x / 2 - star x ⬝ᵥ J *ᵥ y₀
  have hσ_smooth : ContDiff ℝ ∞ σ := by
    simp only [σ, dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    fun_prop
  have hσ_trace (x : m → ℂ) : σ x + star (σ x) = star (y₀ - x) ⬝ᵥ J *ᵥ (y₀ - x) := by
    simp only [σ, star_sub, star_div₀, star_dotProduct_mulVec_comm hJ, star_ofNat, mulVec_sub,
      sub_dotProduct,
      dotProduct_sub, hy₀]
    ring
  have hσ_ne : ∀ᶠ x in nhds x₀, σ x ≠ 0 :=
    hσ_smooth.continuous.continuousAt.eventually_ne (by simpa [σ, hx₀] using h_pair)
  obtain ⟨ρ, hρ_smooth, hρ_ne, hρ_eq⟩ := exists_contDiff_mem_eventually_eq_self hσ_ne
  refine ⟨fun x ↦ quasiReflection hJ hJ_unit (y₀ - ρ x) (.mk0 (σ (ρ x)) (hρ_ne x))
    (hσ_trace (ρ x)), ?_, ?_⟩
  · have h_inv : ContDiff ℝ ∞ fun x ↦ (σ (ρ x))⁻¹ := (hσ_smooth.comp hρ_smooth).inv hρ_ne
    refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
    suffices h_entry : ContDiff ℝ ∞ fun x ↦ (1 : Matrix m m ℂ) i j - (σ (ρ x))⁻¹ *
        ((y₀ i - ρ x i) * ∑ l, starRingEnd ℂ (y₀ l - ρ x l) * J l j) by
      simpa [quasiReflection, vecMulVec_apply, vecMul, dotProduct] using h_entry
    fun_prop
  · filter_upwards [hρ_eq, hσ_ne] with x hx h_ne h_iso
    have h_form : star (y₀ - x) ⬝ᵥ J *ᵥ y₀ = σ x := by simp [σ, hy₀, h_iso]
    -- the quasi-reflection subtracts from `y₀` the vector `y₀ - x`, with coefficient `1`;
    -- `-star_sub` keeps the form in the shape of `h_form`
    suffices h_reflect : y₀ - ((σ x)⁻¹ * (star (y₀ - x) ⬝ᵥ J *ᵥ y₀)) • (y₀ - x) = x by
      simpa [quasiReflection, hx, sub_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec,
        smul_smul, -star_sub] using h_reflect
    rw [h_form, inv_mul_cancel₀ h_ne, one_smul, sub_sub_cancel]

/-- Let `x₀ ≠ 0` be isotropic for the form of `signMatrix ε`, the diagonal matrix of the signs `ε`.
There are elements `k x` of its unitary group `USign ε`, smooth in `x`, that carry `x₀` to `x` for
all isotropic `x` near `x₀`. -/
lemma exists_contDiff_eventually_mulVec_eq {ε : m → ℤˣ} {x₀ : m → ℂ} (h_ne : x₀ ≠ 0)
    (h_iso : star x₀ ⬝ᵥ signMatrix ε *ᵥ x₀ = 0) :
    ∃ k : (m → ℂ) → USign ε, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀,
        star x ⬝ᵥ signMatrix ε *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ x₀ = x := by
  -- Pass from `x₀` to `J x₀`, which is isotropic and not orthogonal to `x₀`, and from there to `x`.
  let J : Matrix m m ℂ := signMatrix ε
  have hJ : Jᴴ = J := IsHermitianInvolution.isHermitian
  have hJJ : J *ᵥ J *ᵥ x₀ = x₀ := by rw [mulVec_mulVec, IsHermitianInvolution.mul_self, one_mulVec]
  have hy_iso : star (J *ᵥ x₀) ⬝ᵥ J *ᵥ J *ᵥ x₀ = 0 := by
    rwa [hJJ, star_mulVec, hJ, ← dotProduct_mulVec]
  have h_pair : star x₀ ⬝ᵥ J *ᵥ J *ᵥ x₀ ≠ 0 := by
    open _root_.ComplexOrder in rwa [hJJ, Ne, dotProduct_star_self_eq_zero]
  obtain ⟨r, hr_smooth, hr⟩ : ∃ r : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x ↦ (r x : Matrix m m ℂ)) ∧
      ∀ᶠ x in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (r x : Matrix m m ℂ) *ᵥ J *ᵥ x₀ = x :=
    exists_contDiff_carrying_isotropic hJ IsHermitianInvolution.isUnit h_iso hy_iso h_pair
  have hr₀ : (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ x₀ = J *ᵥ x₀ :=
    calc _ = (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ (r x₀ : Matrix m m ℂ) *ᵥ J *ᵥ x₀ := by
          rw [hr.self_of_nhds h_iso]
      _ = J *ᵥ x₀ := by rw [mulVec_mulVec, Subgroup.coe_inv, Units.inv_mul, one_mulVec]
  refine ⟨fun x ↦ r x * (r x₀)⁻¹, contDiff_matrix_mul.comp (hr_smooth.prodMk contDiff_const), ?_⟩
  filter_upwards [hr] with x h_carry hx
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hr₀, h_carry hx]

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.DeRhamPeriods
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The cyclotomic action on μ, the period t, and the de Rham field B_dR

This file studies the Galois and Frobenius actions on Fontaine's period rings for `ℂ_[p]`. We write
A_inf = `New.Period.Ainf` (Witt vectors of `OFlat`, the tilt of the integers of `ℂ_[p]`),
ε = `New.Period.epsTilt` (a compatible system of `p`-power roots of unity in the tilt), μ = [ε] − 1,
ξ for the generator of the kernel of θ, φ for Frobenius (`New.Period.frobEnd`) and χ for the
cyclotomic character `New.cyclotomicGp`. Let B_dR⁺ = `New.Period.BdRPlus`, the ξ-adic completion of
B⁺ = `New.Period.BPlus`. The fraction field B_dR of B_dR⁺ contains B = B⁺[1/μ] and Q̄_p
equivariantly.

## Main definitions and results

* `New.Lift.mu_sq_dvd_smul_mu_sub`: in `New.Period.Ainf`, the Witt vectors of the tilt of the
  integers of `ℂ_[p]`, an element `g` of the Galois group `New.Gp p` sends `μ = [ε] - 1` to `χ(g) μ`
  modulo `μ ^ 2`. Here `ε` is `New.Period.epsTilt` and `χ` is the cyclotomic character. The
  divisibility `μ ^ 2 ∣ g μ - χ(g) μ` holds in `A_inf` itself; the proof checks it modulo every
  power of the ideal `(p, ξ)`, where `ξ` generates the kernel of Fontaine's map `θ`.
* `New.Period.exists_tPeriod`: some unit multiple `t` of `p μ` has `φ t = p t` and `g t = χ(g) t`.
* `New.Period.BdR`: the fraction field of B_dR⁺; G_p acts on it and B embeds in it equivariantly.
* An embedding of Q̄_p in B_dR⁺, got by lifting along θ since Q̄_p is formally étale over ℚ_p;
  `New.Period.thetaBdR_algebraMap_padicAlgCl` says it is a section of θ,
  `New.Period.BdR.smul_algebraMap_padicAlgCl` that it is G_p-equivariant.
* `New.Period.Bmax.fundamental_sequence_surjective`: (φ − 1, inclusion) maps B onto
  B × B_dR / B_dR⁺, the surjectivity in the fundamental exact sequence.

Notions from other files:
* `New.Period.Amax`: The ring A, the p-adic completion of A_inf[ξ/p]; B⁺ = A[1/p].
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = Σ_{0 ≤ i < p} [ε^{1/p}]^i of A_inf; ξτ = μ and φ(τ) = μ.

## Relation to the literature

Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
replaces B_cris and the period t is built without logarithms. The part of Fontaine's regularity that
is used, namely that the invariants of the fraction field of B already lie in B, is proved in
`Lib.PadicHodge.Crystalline.Regularity` (`New.Period.fontaine_regularity`). Source: P. Colmez,
Théorie d'Iwasawa des représentations de de Rham d'un corps local, Ann. of Math. 148 (1998),
III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques, Astérisque 223 (1994); X. Caruso, An
introduction to p-adic period rings (2019), §3.
-/

noncomputable section

/-! ## The action of G_p on μ modulo μ² -/

namespace New.Period

/-!
## The period t with φt = pt and gt = χ(g)t

The period is constructed without logarithms, in `New.Period.Amax`, the `p`-adic completion of
`A_inf[ξ / p]`.
-/

/-!
## The field B_dR, the embedding of Q̄_p, and the fundamental sequence

The de Rham period field and its relation to the crystalline ring. Notation:
B⁺ = `New.Period.BPlus`, B = B⁺[1/μ] = `New.Period.Bmax`, B_dR⁺ = `New.Period.BdRPlus` (the ξ-adic
completion of B⁺), with θ : B_dR⁺ → ℂ_p (`New.Period.thetaBdR`) and the Frobenius φ on B
(`New.Period.frobEnd`).
-/

section BdR

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulSemiringAction _root_.nonZeroDivisors _root_.AdicCompletion _root_.IsLocalization _root_.IsLocalization.Away _root_.GRHReadable.New.Period.BdRPlus _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.Ideal.Algebra _root_.Algebra.FormallySmooth _root_.IsScalarTower _root_.GRHReadable.New.Period.BPlus _root_.NeZero _root_.IsFractionRing _root_.Ideal.IsFractionRing _root_.algebraMap

variable {p : ℕ} [ThePrime p]
  {R : Type*} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus] [SMulDistribClass (Gp p) R BPlus]
  {S : Type*} [CommRing S] [SMul R S]

instance instSMulCommClassFrobGalPadicBmax : SMulCommClass FrobGal ℚ_[p] Bmax where
  smul_comm g := map_smul ((toAlgHom ℤ_[p] Bmax g).extendScalarsOfIsLocalization ℚ_[p] ℤ_[p]⁰)

/-! ### The Galois action on B_dR⁺ and the field B_dR -/

attribute [local instance] FormallyEtale.of_isSeparable

/-! ### θ, the embedding of Q̄_p, and the fundamental sequence -/

end BdR

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Set end GRHReadable.Set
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

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-- `ρ` is crystalline: the elements of `Bmax ⊗ T` fixed by `j(g) ⊗ ρ(g)` for all `g` in `Γ` span
`Bmax ⊗ T` over `Bmax`. -/
abbrev IsCrystalline : Prop := IsAdmissible ρ ⊤

/-! ### Weil pairs and potentially crystalline representations -/

/-- For `s` in `Gp p` = Gal(ℚ̄_p/ℚ_p), `(s, 0)` is a Weil pair (that is, `s` acts trivially on the
residue field of the valuation ring of ℚ̄_p) if and only if `s` lies in the inertia group of that
valuation ring. -/
lemma isWeilPair_zero_iff {s : Gp p} : IsWeilPair s 0 ↔ s ∈ inertiaGroup (Gp p) (intQpBar p) := by
  rw [IsWeilPair, pow_zero]
  -- The inertia group is by definition the set of Frobenius elements for `q = 1`.
  exact inv_mem_iff (H := inertiaGroup (Gp p) (intQpBar p))

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

section NearOne

open _root_.Module _root_.Filter _root_.Topology _root_.nonZeroDivisors _root_.AlgHom

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

/-- If `j : Γ → Gp p` is an open embedding for a topology on `Γ`, the filter near `1` on `Γ` is the
filter of neighbourhoods of `1`. -/
lemma nearOne_eq_nhds_one [TopologicalSpace Γ] (hj : IsOpenEmbedding 𝒥.toGp) :
    nearOne Γ = 𝓝 1 := by simp [nearOne, hj.nhds_eq_comap]

end NearOne

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Period

/-!
## Admissibility: equivariant maps, finer filters, pull-back, Tate twists

* `New.Period.periodTensorMap`, `New.Period.tensorAction_periodTensorMap`: the map `b ⊗ x ↦ b ⊗ f x`
  and the diagonal actions.
* `New.Period.fixedPeriods.periodTensorMap_mem`,
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`: transfer along equivariant maps.
* `New.Period.IsAdmissible.mono`, `New.Period.IsAdmissible.tate_twist`,
  `New.Period.IsPotentiallyCrystalline.comp`: finer filters, Tate twists and pull-back.
-/

section Admissible

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Module _root_.Function _root_.GRHReadable.Set _root_.Set _root_.Multiplicative _root_.TensorProduct.AlgebraTensorModule

variable {p : ℕ} [ThePrime p]
  {Γ R T R' T' : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [CommRing R'] [AddCommGroup T'] [Module R' T']
  [Algebra ℤ_[p] R'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [𝒥 : OverGp Γ p]
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {F F' : Filter Γ}
  {B B' M : Type*} [CommRing B] [Algebra ℤ_[p] B] [Monoid M] [MulSemiringAction M B]
  [SMulCommClass M ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] [MulSemiringAction M B']
  [SMulCommClass M ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] [SMulDistribClass M B B']
  {f : T →ₗ[ℤ_[p]] T'} {Γ' : Type*} [Group Γ'] (φ : Γ' →* Γ) (m n : M) (g k : End R T)

/-! ### The semilinear maps `tensorAction` -/

/-! ### Criteria for admissibility and its stability -/

/-- An element `x` of `B ⊗ T` lies in `fixedPeriods ρ B F` if and only if `j(g) ⊗ ρ(g)` fixes it
for `F`-almost all `g`. -/
lemma mem_fixedPeriods_iff [MulSemiringAction (Gp p) B] [SMulCommClass (Gp p) ℤ_[p] B]
    {x : B ⊗[ℤ_[p]] T} :
    x ∈ fixedPeriods ρ B F ↔ ∀ᶠ g : Γ in F, tensorAction B (toGp g) (ρ g) x = x := Iff.rfl

/-- If `1 ⊗ x` lies in the `Bmax`-span of the periods fixed along `F` for every `x` in `T`, then
`ρ` is admissible along `F`. -/
lemma isAdmissible_of_one_tmul_mem_span
    (h_mem : ∀ x : T, (1 : Bmax) ⊗ₜ[ℤ_[p]] x ∈ span Bmax (fixedPeriods ρ Bmax F)) :
    IsAdmissible ρ F := by
  -- The elements `1 ⊗ x` span `Bmax ⊗ T` over `Bmax`.
  rw [IsAdmissible, eq_top_iff, ← baseChange_top, baseChange_eq_span, span_le]
  rintro _ ⟨x, -, rfl⟩
  exact h_mem x

/-- Here `ρ` is admissible along a filter `F` on `Γ` when the elements of `Bmax ⊗ T` fixed by
`j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`; `j : Γ → Gp p` is the map with
open image given by `OverGp Γ p`. If `ρ` is admissible along `F`, it is admissible along every finer
filter `F' ≤ F`, because an element fixed for `F`-almost all `g` is fixed for `F'`-almost all
`g`. -/
lemma IsAdmissible.mono (h_adm : IsAdmissible ρ F) (h_le : F' ≤ F) : IsAdmissible ρ F' := by
  have h_subset : fixedPeriods ρ Bmax F ⊆ fixedPeriods ρ Bmax F' :=
    fun y hy ↦ mem_fixedPeriods_iff.mpr ((mem_fixedPeriods_iff.mp hy).filter_mono h_le)
  exact eq_top_mono (span_mono h_subset) h_adm

/-- A crystalline representation is potentially crystalline: the filter `nearOne Γ` is finer than
`⊤`. -/
lemma IsCrystalline.isPotentiallyCrystalline (h_crys : IsCrystalline ρ) :
    IsPotentiallyCrystalline ρ := h_crys.mono le_top

/-! ### Pull-back and the filter of elements near 1 -/

end Admissible

/-!
## The action on B ⊗ T in the coordinates of a basis of T

* `New.Period.coordAction`: apply `toGp g` to each coordinate, then multiply by the matrix of `ρ g`.
-/

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

namespace New.Period.IsWeilPair

variable {p : ℕ} [ι : ThePrime p] {m m' : ℕ} {Γ : Type*} {s t : Γ} [Group Γ] {j : Γ →* Gp p}

/-- If `(j s, m)` is a Weil pair and `(j s)⁻¹` acts on the residue field as `x ↦ x ^ q`, then
`q = p ^ m`. -/
lemma eq_pow_of_isFrob (h : IsWeilPair (j s) m) {q : ℕ} (hq : IsFrob (intQpBar p) q (j s)⁻¹) :
    q = p ^ m := by
  -- The `l`-adic cyclotomic character of `(j s)⁻¹`, for a prime `l > p`, is both `q` and `p ^ m`
  -- (`IsFrob.cyclotomicChar_eq`: on `l`-power roots of unity a Frobenius for `q` acts as
  -- `x ↦ x ^ q`).
  obtain ⟨l, hpl, hl⟩ : ∃ l : ℕ, p.succ ≤ l ∧ l.Prime := p.succ.exists_infinite_primes
  have hl_fact : Fact l.Prime := ⟨hl⟩
  have h_not_dvd : ¬p ∣ l := (Nat.prime_dvd_prime_iff_eq ι.out hl).not.mpr (by omega)
  have hval : (intQpBar p).valuation l = 1 := Selmer.valuation_natCast_eq_one h_not_dvd
  exact_mod_cast (hq.cyclotomicChar_eq l hval).symm.trans (h.cyclotomicChar_eq l hval)

end New.Period.IsWeilPair

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] level_besselFrame 

/-- The vector `g⁻¹ f_b` is `e` if and only if `g` sends `e` to the frame vector `f_b`. -/
lemma orbitPoint_eq_iff : orbitPoint b g = e ↔ g *ᵥ e = Pi.single (𝔰.besselFrame b) 1 :=
  -- Matrices act on vectors by `*ᵥ`, so this is `g⁻¹ • f_b = e ↔ g • e = f_b`.
  (inv_smul_eq_iff (g := g)).trans eq_comm

/-- The frame vector `b` is the only basis vector of floor `b` and level at most `b`. -/
lemma eq_besselFrame_of_floorOf_eq {i : 𝔰.BesselIndex} (h_floor : floorOf i = b)
    (h_level : level i ≤ b) : i = 𝔰.besselFrame b := by
  revert i
  -- In each case for `b`, compare floor and level of each kind of index with those of `f_b`.
  induction b using Fin.lastCases <;> simp [level] <;> lia

/-- An element `s` of `H_b = floorGroup b` lies in `Q_{b+1} = partialUnitriangularGroup (b + 1)`
exactly when it fixes the frame vector `f_b = 𝔰.besselFrame b`, that is, when
`orbitPoint b s = s⁻¹ f_b` equals `f_b`. -/
lemma mem_partialUnitriangularGroup_succ_iff (hs : s ∈ floorGroup b) :
    s ∈ partialUnitriangularGroup (b + 1) ↔ orbitPoint b s = Pi.single (𝔰.besselFrame b) 1 := by
  have h_column : orbitPoint b s = Pi.single (𝔰.besselFrame b) 1 ↔
      ∀ i : 𝔰.BesselIndex, s.val i (𝔰.besselFrame b) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (𝔰.besselFrame b) := by
    rw [orbitPoint_eq_iff]
    simp [funext_iff, ← Matrix.one_apply, Pi.single_apply]
  rw [h_column, mem_partialUnitriangularGroup]
  refine ⟨fun h_unitri i ↦ ?_, fun h_frame i j _ hj ↦ ?_⟩
  · by_cases hi : level (𝔰.besselFrame b) ≤ level i
    · exact h_unitri i _ hi (.inl (by simp [floorOf_besselFrame, level_besselFrame]))
    · -- A row of level below `b` has floor below `b`, so there `s` agrees with `1`.
      obtain ⟨h_low, h_pair⟩ : floorOf i < b ∧ floorOf i < 𝔰.ϱ := by grind
      exact floorGroup_apply_row hs i _ h_low h_pair
  · by_cases h_floor : floorOf j < b
    · exact mem_floorGroup.1 hs i j h_floor
    · -- The only other column with a condition is that of the frame vector.
      obtain ⟨h_floor_eq, h_level⟩ : floorOf j = b ∧ level j ≤ b := by lia
      rw [eq_besselFrame_of_floorOf_eq h_floor_eq h_level]
      exact h_frame i

/-- Two elements `σ`, `τ` of `H_b = floorGroup b` that send the frame vector `f_b` to the same
vector (`orbitPoint b σ⁻¹` is `σ f_b`) differ on the right by an element of `Q_{b+1} ∩ H_b`. -/
lemma inv_mul_mem_of_orbitPoint_eq (hσ : σ ∈ floorGroup b) (hτ : τ ∈ floorGroup b)
    (h_orbit : orbitPoint b σ⁻¹ = orbitPoint b τ⁻¹) :
    σ⁻¹ * τ ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b := by
  have h_mem : σ⁻¹ * τ ∈ floorGroup b := mul_mem (inv_mem hσ) hτ
  have h_image : τ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 =
      σ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := by
    simpa [orbitPoint] using h_orbit.symm
  refine mem_inf.2 ⟨(mem_partialUnitriangularGroup_succ_iff h_mem).2 (orbitPoint_eq_iff.2 ?_),
    h_mem⟩
  calc (σ⁻¹ * τ).val.val *ᵥ Pi.single (𝔰.besselFrame b) 1
      = σ⁻¹.val.val *ᵥ τ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := (mulVec_mulVec _ _ _).symm
    _ = σ⁻¹.val.val *ᵥ σ.val.val *ᵥ Pi.single (𝔰.besselFrame b) 1 := by rw [h_image]
    _ = Pi.single (𝔰.besselFrame b) 1 := by simp [mulVec_mulVec, -mulVec_single]

/-- For `l ≥ ϱ` the group `𝒩_{<l} = unipotentBelow l` is the whole unitriangular group `𝖴`. -/
lemma unipotentBelow_eq_besselU (hl : 𝔰.ϱ ≤ l) : unipotentBelow l = T.besselU := by
  ext
  grind [mem_besselU]

/-! ### Inclusions, monotonicity and extreme cases -/

/-- The groups `Q_l = partialUnitriangularGroup l` decrease as `l` grows. -/
lemma partialUnitriangularGroup_anti : Antitone T.partialUnitriangularGroup := by
  grind [SetLike.le_def, Antitone]

/-- The fixers `H_l = floorGroup l` decrease as `l` grows. -/
lemma floorGroup_anti : Antitone T.floorGroup := by
  grind [SetLike.le_def, Antitone]

/-- The fixer `H_l` is trivial for `l ≥ ϱ + 2`, as every floor is at most `ϱ + 1`. -/
lemma floorGroup_eq_bot (hl : 𝔰.ϱ + 2 ≤ l) : T.floorGroup l = ⊥ := by
  refine bot_unique fun g hg ↦ ?_
  ext i j
  exact mem_floorGroup.1 hg i j (by grind [floorOf_level_cases j])

/-- In the fixer `H_ϱ` of all hyperbolic pairs, `Q_{ϱ+1}` cuts out the fixer `H_{ϱ+1}` of these
pairs and of `z`. -/
lemma partialUnitriangularGroup_inf_floorGroup_last :
    partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top = T.floorGroup 𝔰.n := by
  ext
  grind [mem_inf]

/-- The fixer `H_l` of the floors below `l` meets the unitriangular group `𝒩_{<j}` of the floors
below `j` trivially when `j ≤ l` or `ϱ ≤ l`. -/
lemma eq_one_of_mem_floorGroup_inf (hg : g ∈ floorGroup l ⊓ unipotentBelow j)
    (hj : j ≤ l ∨ 𝔰.ϱ ≤ l) : g = 1 := by
  obtain ⟨hg_floor, hg_unipotent⟩ := mem_inf.1 hg
  ext row col
  by_cases h_fixed : floorOf row < l ∧ floorOf row < 𝔰.ϱ ∨ floorOf col < l
  · exact apply_eq_one_apply_of_mem_floorGroup hg_floor row col h_fixed
  · -- Otherwise both indices are given the middle level `ϱ`.
    exact mem_unipotentBelow.1 hg_unipotent row col (by grind)

/-! ### Conjugation and projections -/

/-- Let `l ≤ ϱ` and let `s` fix the basis vectors of floor below `l`. Applying the block of `s` on
the indices of floor at least `l` and then extending by zero is the same as extending by zero and
then applying `s`. -/
lemma inclMatrix_mulVec_floor_block (hl : l ≤ 𝔰.ϱ) (hs : s ∈ floorGroup l)
    (u : {i : 𝔰.BesselIndex // l ≤ floorOf i} → A) :
    inclMatrix A Subtype.val *ᵥ
        s.val.val.toSquareBlockProp (fun i : 𝔰.BesselIndex ↦ l ≤ floorOf i) *ᵥ u =
      s.val.val *ᵥ inclMatrix A Subtype.val *ᵥ u := by
  rw [mulVec_mulVec, mulVec_mulVec, mul_inclMatrix]
  congr 1
  ext i j
  -- Extend the column `j` of the block by zero; `s` vanishes in the rows of floor below `l`.
  change (inclMatrix A Subtype.val *ᵥ
    fun k : {i : 𝔰.BesselIndex // l ≤ floorOf i} ↦ s.val k j) i = s.val i j
  rw [inclMatrix_val_mulVec]
  split_ifs with hi
  · rfl
  · rw [apply_eq_one_apply_of_mem_floorGroup hs i j (.inl (by lia)), one_apply_ne (by grind)]

/-- For `σ` in the fixer `H_b` of the floors below `b` and `s` in `Q_{b+1}`, the column of `σ` at
the frame vector `f_b` vanishes in the rows of floor below `b` and is that of `σ * s` in the other
rows. -/
lemma floorGroup_apply_besselFrame (hσ : σ ∈ floorGroup b)
    (hs : s ∈ partialUnitriangularGroup (b + 1)) (i : 𝔰.BesselIndex) :
    σ.val i (𝔰.besselFrame b) =
      if floorOf i < b then 0 else (σ * s).val i (𝔰.besselFrame b) := by
  split_ifs with hi
  · grind [one_apply_ne]
  -- Compare `σ * 1` with `σ * s` term by term: row `i` of `σ` vanishes in the columns of floor
  -- below `b`, and in the other rows the column `𝔰.besselFrame b` of `s` is that of `1`.
  have h_term (k : 𝔰.BesselIndex) :
      σ.val i k * (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) k (𝔰.besselFrame b) =
        σ.val i k * s.val k (𝔰.besselFrame b) := by
    by_cases hk : floorOf k < b
    · rw [mem_floorGroup.1 hσ i k hk, one_apply_ne (by grind), zero_mul, zero_mul]
    · grind
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ h_term k

/-- A column of `weylOn P p` on a floor that is exchanged has its only entry in the opposite row. -/
lemma weylOn_apply_of_swapped {p : ℕ → A} (i : 𝔰.BesselIndex) {k : 𝔰.BesselIndex}
    (hk : P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k))) :
    (weylOn P p : T.G).val i k =
      if i = oppositeIndex k then
        if level k < 𝔰.ϱ then p (floorOf k) else (star (p (floorOf k)))⁻¹ʳ
      else 0 := by
  simp [weylOn, hk]

/-- The Weyl element `weylOn P p`, which exchanges the hyperbolic pairs on the floors satisfying
`P`, commutes with the fixer `H_l` of the floors below `l` if `P` holds only below `l`. -/
lemma commute_weylOn {p : ℕ → A} (hP : ∀ a : ℕ, P a → a < l) (hs : s ∈ floorGroup l) :
    Commute (weylOn P p) s := by
  classical
  ext i k
  have h_entry (i j : 𝔰.BesselIndex) (hij : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
      s.val i j = if i = j then 1 else 0 := apply_eq_one_apply_of_mem_floorGroup hs i j hij
  have h_weyl (i j : 𝔰.BesselIndex) : (weylOn P p : T.G).val i j =
      if P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p (floorOf j)) then
        if i = oppositeIndex j then
          if level j < 𝔰.ϱ then p (floorOf j) else (star (p (floorOf j)))⁻¹ʳ
        else 0
      else if i = j then 1 else 0 := by
    grind only [weylOn_apply_of_swapped, weylOn_apply_of_not_swapped, Matrix.one_apply]
  -- Row `i` of `weylOn P p` vanishes outside the column `i'`, and column `k` outside the row `k'`.
  let i' : 𝔰.BesselIndex :=
    if P (floorOf i) ∧ floorOf i < 𝔰.ϱ ∧ IsUnit (p (floorOf i)) then oppositeIndex i else i
  let k' : 𝔰.BesselIndex :=
    if P (floorOf k) ∧ floorOf k < 𝔰.ϱ ∧ IsUnit (p (floorOf k)) then oppositeIndex k else k
  have h_left : (weylOn P p * s).val i k = (weylOn P p : T.G).val i i' * s.val i' k :=
    sum_eq_single i' fun j ↦ by grind (splits := 20) only
                                  [oppositeIndex_involutive_and_floorOf_level j]
  have h_right : (s * weylOn P p).val i k = s.val i k' * (weylOn P p : T.G).val k' k :=
    sum_eq_single k' (by grind only)
  rw [h_left, h_right]
  -- On an exchanged floor, which is below `l`, the rows and columns of `s` are those of `1`.
  grind (splits := 20) only [oppositeIndex_involutive_and_floorOf_level]

/-- The Weyl element of length `l + 1` is the Weyl element of floor `l` with parameter `p l` times
the Weyl element of length `l`. -/
lemma weylElem_succ : (weylElem (l + 1) p : T.G) = floorWeyl l (p l).val * weylElem l p := by
  ext i k
  by_cases hk : floorOf k < l ∧ floorOf k < 𝔰.ϱ
  · -- The right factor moves `k` to the opposite index, which the left factor fixes.
    have h_floor : floorOf (oppositeIndex k) ≠ l := by
      grind only [oppositeIndex_involutive_and_floorOf_level k]
    by_cases hi : i = oppositeIndex k <;>
      simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, hk, hk.left.le, h_floor, hi]
  · -- The right factor fixes `k`; both sides move it exactly when its floor is `l < ϱ`.
    have h_iff : floorOf k ≤ l ∧ floorOf k < 𝔰.ϱ ↔ floorOf k = l ∧ floorOf k < 𝔰.ϱ := by lia
    by_cases hl : floorOf k = l ∧ floorOf k < 𝔰.ϱ
    · simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, ← hl.left, hl.right]
    · simp [weylElem, weylOn, floorWeyl, Matrix.mul_apply, hk, h_iff, hl]

/-- The Weyl element of length `l` commutes with the fixer of the floors below `l`. -/
lemma commute_weylElem (hs : s ∈ floorGroup l) : Commute (weylElem l p) s :=
  commute_weylOn (fun _ ha ↦ ha) hs

lemma weylElem_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) :=
  (commute_weylElem hs).left_comm g

lemma weylElem_inv_left_comm (hs : s ∈ floorGroup l) :
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) :=
  (commute_weylElem hs).inv_left.left_comm g

/-- For `s` in the fixer `H_l` of the floors below `l`, the Weyl element `w_p` of length `l` and its
inverse can be moved past `s` on the left. -/
lemma weylElem_mul_left_comm (hs : s ∈ floorGroup l) :
    weylElem l p * (s * g) = s * (weylElem l p * g) ∧
    (weylElem l p)⁻¹ * (s * g) = s * ((weylElem l p)⁻¹ * g) :=
  ⟨weylElem_left_comm hs, weylElem_inv_left_comm hs⟩

/-- The diagonal entry `b` of the frame Gram matrix of `σ τ⁻¹`, that is the hermitian product of
`f_b` and `σ τ⁻¹ f_b`, is the hermitian product of `σ⁻¹ f_b = orbitPoint b σ` and
`τ⁻¹ f_b = orbitPoint b τ` (for isometries `σ τ : T.G` and `b : Fin 𝔰.n`), where `f_b` is the frame
vector number `b`. -/
lemma frameGram_eq_form_orbitPoint :
    T.frameGram (σ * τ⁻¹).val b b = star (orbitPoint b σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint b τ := by
  -- Move both vectors by the isometry `σ`, which takes `orbitPoint b σ` to the frame vector.
  rw [← U.form_mulVec_mulVec σ, orbitPoint_eq_iff.1 rfl, orbitPoint, mulVec_mulVec, mulVec_mulVec]
  simp [frameGram, mul_assoc]

/-- The hermitian product of `e_a` with its image `c e*_a` under the Weyl element of floor `a`
is `c`. -/
lemma frameGram_floorWeyl (c : Aˣ) :
    T.frameGram (floorWeyl a c : T.G).val a.castSucc a.castSucc = c := by
  simp [frameGram, floorWeyl, weylOn, level, Matrix.mul_apply]

/-! ### Leading minors of the products of the frame vectors -/

/-- An element `s` of `Q_l` changes each frame vector of index below `l` by a combination of the
earlier ones. So a right factor `s` keeps the leading minors of order `j ≤ l` of the block of a
matrix `M` on the frame. -/
lemma leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup {l : ℕ} {s : T.G}
    (hs : s ∈ partialUnitriangularGroup l) {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l)
    (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    leadingMinor ((M * s.val.val).submatrix 𝔰.besselFrame 𝔰.besselFrame) j =
      leadingMinor (M.submatrix 𝔰.besselFrame 𝔰.besselFrame) j := by
  let f (a : Fin j) : 𝔰.BesselIndex := 𝔰.besselFrame (a.castLE j.is_le)
  have f_injective : Function.Injective f := besselFrame_injective.comp (Fin.castLE_injective _)
  have f_level (a : Fin j) : level (f a) = a := level_besselFrame _
  have f_floor (a : Fin j) : floorOf (f a) = a := floorOf_besselFrame
  have h_column (i : 𝔰.BesselIndex) (b : Fin j) (hi : b ≤ level i) :
      s.val.val i (f b) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i (f b) :=
    have hb : b.val < l := b.is_lt.trans_le hj
    mem_partialUnitriangularGroup.1 hs i (f b) ((f_level b).trans_le hi)
      (.inl ⟨(f_floor b).trans_lt hb, (f_level b).trans_lt hb⟩)
  -- An index of level below `b` is that of an earlier frame vector.
  have h_level (i : 𝔰.BesselIndex) (hi : i ∉ Set.range f) (b : Fin j) : b ≤ level i := by
    by_contra! h_lt
    have h_floor : floorOf i = level i := by grind [floorOf_level_cases i]
    exact hi ⟨⟨level i, h_lt.trans b.is_lt⟩, (eq_besselFrame_of_floorOf_eq h_floor le_rfl).symm⟩
  have h_block : (M * s.val.val).submatrix f f = M.submatrix f f * s.val.val.submatrix f f := by
    ext a b
    rw [submatrix_apply, mul_apply, mul_apply]
    refine (sum_of_injective f f_injective _ _ (fun i hi ↦ ?_) fun _ ↦ rfl).symm
    rw [h_column i b (h_level i hi b), one_apply_ne fun h_eq ↦ hi ⟨b, h_eq.symm⟩, mul_zero]
  have h_det : (s.val.val.submatrix f f).det = 1 := by
    refine det_eq_one_of_unitriangular (lev := Fin.val) fun a b hba ↦ ?_
    rw [← submatrix_one f f_injective]
    exact h_column (f a) b (hba.trans_eq (f_level a).symm)
  exact det_eq_of_eq_mul_det_one _ h_det h_block

/-- The leading minors of order `j ≤ l` of the matrix `T.frameGram γ` of the products
`h(f_a, γ f_b)` of the frame vectors, h being the form `splitGram T`, do not change when `γ` is
multiplied on either side by elements of `Q_l`. Here `Q_l` = `partialUnitriangularGroup l`, whose
elements agree with the identity at each entry (i, j) with level j ≤ level i whose column j has
floor and level below l. -/
lemma leadingMinor_frameGram_partialUnitriangularGroup_mul {l : ℕ} {s s' : T.G}
    (hs : s ∈ partialUnitriangularGroup l) (hs' : s' ∈ partialUnitriangularGroup l) (γ : T.G)
    {j : Fin (𝔰.n + 1)} (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (s⁻¹ * γ * s').val.val) j =
      leadingMinor (T.frameGram γ.val.val) j := by
  -- With `J = T.splitGram` we have `J s⁻¹ = sᴴ J`, so the conjugate transpose turns the factor on
  -- the left into a factor on the right.
  have h_form : T.splitGram * (s⁻¹ * γ * s').val.val =
      ((T.splitGram * γ.val.val)ᴴ * s.val.val)ᴴ * s'.val.val := by
    simp [← Matrix.mul_assoc, ← U.form_mul_inv_eq]
  have h_conj (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
      leadingMinor (Mᴴ.submatrix 𝔰.besselFrame 𝔰.besselFrame) j =
        star (leadingMinor (M.submatrix 𝔰.besselFrame 𝔰.besselFrame) j) :=
    det_conjTranspose ((M.submatrix _ _).submatrix _ _)
  rw [frameGram, h_form, leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup hs' hj, h_conj,
    leadingMinor_submatrix_mul_of_mem_partialUnitriangularGroup hs hj, h_conj, star_star, frameGram]

/-- Let `l ≤ ϱ`, and let `w_p = weylElem l p` be the isometry with `e_a ↦ p a • e*_a` and
`e*_a ↦ e_a / conj (p a)` for `a < l`, fixing the other basis vectors. For `j ≤ l`, the leading
principal minor of order `j` of `frameGram w_p` equals `p 0 * ⋯ * p (j - 1)`. Here `frameGram w_p`
is the matrix of the products `h(f_a, w_p f_b)`, and `f = (e_0, …, e_{ϱ-1}, z)` is the frame. -/
lemma leadingMinor_frameGram_weylElem {l : ℕ} (hl : l ≤ 𝔰.ϱ) (p : ℕ → Aˣ) {j : Fin (𝔰.n + 1)}
    (hj : j.val ≤ l) :
    leadingMinor (T.frameGram (weylElem l p : T.G).val.val) j =
      (∏ a ∈ Finset.range j, p a).val := by
  -- `w_p` sends `e_b` to `p b` times `e*_b`, so the block is diagonal.
  have h_frame (a : Fin j) : 𝔰.besselFrame (a.castLE j.is_le) = inl ⟨a, by lia⟩ :=
    besselFrame_castSucc ⟨a, by lia⟩
  have h_block : (T.frameGram (weylElem l p : T.G).val.val).submatrix (Fin.castLE j.is_le)
      (Fin.castLE j.is_le) = diagonal fun a : Fin j ↦ (p a).val := by
    ext a b
    have hb : b.val < l := by lia
    simp +contextual [frameGram, h_frame, weylElem, weylOn, level, Matrix.mul_apply, diagonal_apply,
      hb, hb.trans_le hl, Fin.ext_iff]
  rw [leadingMinor, h_block, det_diagonal, Units.coe_prod, Finset.prod_range]

/-! ### Action on coordinates of vectors -/

/-- If the coordinates `e*_b` of `v : 𝔰.BesselIndex → A` with `b < j` vanish (`j : ℕ`), an element
of the unitriangular group `𝒩_{<j}` of the floors below `j` keeps the coordinates of `v` of floor at
least `j` and those of level above `ϱ`. -/
lemma unipotentBelow_mulVec_apply (hg : g ∈ unipotentBelow j)
    (hv : ∀ b : Fin 𝔰.ϱ, b < j → v (eStar b) = 0) (i : 𝔰.BesselIndex)
    (hi : j ≤ floorOf i ∨ 𝔰.ϱ < level i) :
    (g *ᵥ v) i = v i := by
  -- Compare with `1 *ᵥ v` term by term: where row `i` of `g` may differ from `1`, `v` vanishes.
  conv_rhs => rw [← one_mulVec v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change g.val i k * v k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i k * v k
  grind [level_le_or_exists_eq_eStar k]

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

export Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

/-- An isometry lies in the congruence subgroup of level `g` over `Q` exactly when it lies in
`GL(Q)` and `g⁻¹ (u - 1)` has entries in `Q`. -/
lemma mem_unitaryLevel_splitGram_iff :
    u ∈ unitaryLevel Q g T.splitGram ↔
      u.val ∈ intGL 𝔰.BesselIndex Q ∧ IsIntMatrix Q (g⁻¹ • (u.val.val - 1)) :=
  Iff.rfl

/-- If `u` is integral over `Q` and congruent to `1` modulo `g` (`New.unitaryLevel`), the sum of
its entries just above the diagonal on the frame is divisible by `g` in `Q`. -/
lemma inv_mul_simpleRootSum_mem (hu : u ∈ unitaryLevel Q g T.splitGram) :
    (g⁻¹ : Rˣ) * simpleRootSum u ∈ Q := by
  rw [simpleRootSum, mul_sum]
  refine sum_mem fun a _ ↦ ?_
  have h_entry :
      (g⁻¹ • (u.val.val - 1)) (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) ∈ Q :=
    (mem_unitaryLevel_splitGram_iff.1 hu).right _ _
  have h_ne : 𝔰.besselFrame a.castSucc ≠ 𝔰.besselFrame a.succ :=
    besselFrame_injective.ne castSucc_lt_succ.ne
  rwa [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne h_ne, sub_zero, Units.smul_def,
    smul_eq_mul] at h_entry

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.QuadricDisintegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures on hermitian quadrics: existence and uniqueness of disintegrations

This file develops measure theory on hermitian quadrics over a "place" `A`. The result is a measure
that is written `Dirac(h(x, x) - Γ) dx` and is determined by the disintegration property. Quadrics
and disintegrations are indexed by skew elements `b`, with `Γ = δ⁻¹ * b` for a skew unit δ.

* `New.Floors.Place`: the data and properties of a place. Here `skewMeasure`, written ν, is a Haar
  measure on the skew elements, and `skewUnit`, written δ, is a skew unit. For hermitian Γ, the
  element δΓ is skew (`New.Floors.Place.skewUnitMul`).
* `New.Floors.Place.flatChart`, `New.Floors.Place.quadricMeasure`: for hermitian `T`, an explicit
  chart of `h(x, x) = δ⁻¹ * b`, and the image of the flat measure under it. Here `h` is a hyperbolic
  plane plus `T` (`New.Floors.planeSumGram`).
* `New.Floors.Place.IsDisintegration`: disintegrations along `h(x, x)`. For hermitian `T`, the chart
  measures form a disintegration of the volume (`New.Floors.Place.isDisintegration_quadricMeasure`).
  Disintegrations are unique at every skew `b` (`New.Floors.Place.IsDisintegration.unique`). They
  move along a matrix `M` with `Mᴴ * J * M = T` that has a left inverse
  (`New.Floors.Place.IsDisintegration.map`).

Notation: for a ring with involution, `skewAdjoint A` is the group of elements with `star x = -x`,
and `x⁻¹ʳ` is the ring inverse, which is zero at non-units. The vector `x ⊕ᵥ y` on a disjoint union
of index sets is `x` on the first part and `y` on the second. The group `U T` consists of the
invertible matrices g with `gᴴ * T * g = T`.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Units _root_.Function _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

variable {A}

/-! ### Skew elements -/

variable [P : Place A] {ι : Type} [Fintype ι] [DecidableEq ι] (u : Aˣ) (T : Matrix ι ι A)
  (b : skewAdjoint A) (μ : Measure (ι → A)) {κ : Type*} [Fintype κ]

/-! ### Lemmas on measures, and the hyperbolic plane plus a form -/

/-- For a measure ζ on Z and f, g : Z → [0, ∞], if p holds ζ-almost everywhere and f ≤ g where p
holds, then the lower integral of f is at most that of g. -/
lemma lintegral_le_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x ≤ g x) :
    lintegral ζ f ≤ lintegral ζ g := lintegral_mono_ae (hp.mono hfg)

namespace Place

/-! ### Disintegrations along the form, and scaling of the volume -/

variable {T b μ}

lemma modulus_ne_zero (u : Aˣ) : P.modulus u ≠ 0 := (modulus_ne_zero_and_ne_top u).left

lemma modulus_ne_top (u : Aˣ) : P.modulus u ≠ ∞ := (modulus_ne_zero_and_ne_top u).right

/-! ### Properties of the chart and of disintegrations -/

end Place

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.QuadricBlocks
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Solving the equation of a quadric in a block of coordinates

Let a hermitian form T on A^κ be the orthogonal sum of an orthonormal block and of its complement.
On a quadric in a hyperbolic plane plus T the part w of a vector outside the block is free, and the
part in the block lies on a quadric of the block, whose value is that of the given quadric minus
h(w, w). The measure of the quadric is the volume in w times the measures of these quadrics of the
block. This holds at any place, for any s-finite kernel that disintegrates the volume of the block
along its form.

## Main definitions and results
* `New.Floors.Place.IsSolvedIn`: a measure is the volume in the coordinates outside a block times
  an s-finite kernel of measures in the coordinates of the block, each of mass at most M on a box.
* `New.Floors.Place.IsDisintegration.lintegral_lintegral_comm`: on the orthogonal sum of two
  spaces, each with an s-finite kernel that disintegrates its measure, the equation of a quadric
  may be solved in either of them.
* `New.Floors.Place.IsDisintegration.isSolvedIn_quadricMeasure`: the measure of a quadric is solved
  in an orthonormal block, given an s-finite kernel on the quadrics of the block that disintegrates
  the volume and gives mass at most M to a box.

Notions from other files:
* `New.Floors.Place`: a star ring A with Haar volume, an element τ of trace one, a skew unit δ and
  a Haar measure ν on the skew elements.
* `New.Floors.Place.quadricMeasure`: the measure on the quadric h(y, y) = δ⁻¹ b in a hyperbolic
  plane plus T, the image of a product measure under `New.Floors.Place.flatChart`. Here b, the
  index of the quadric, is skew.
* `New.Floors.Place.IsDisintegration`: a family of measures on the quadrics of a form, continuous
  in the index, whose integral over the index is a given measure.

## Relation to the literature
Elementary: Tonelli's theorem and the invariance of Haar measure.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Sum _root_.Set.Sum _root_.Function _root_.GRHReadable.New.Floors.FloorGroups

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {B κ : Type} [Fintype B] [Fintype κ] {S : Set A} {M : ℝ≥0∞}

/-- An injective map to a finite type κ extends to a bijection onto κ from the disjoint union of
its source with a finite type. -/
lemma exists_equiv_comp_inr_eq {α κ : Type} [Finite κ] {j : α → κ} (hj : Injective j) :
    ∃ (η : Type) (_ : Fintype η) (e : η ⊕ α ≃ κ), e ∘ inr = j := by
  classical
  -- The bijection is the inclusion off the range of `j`, and `j` itself on α.
  let e : {k : κ // k ∉ range j} ⊕ α ≃ κ := (Equiv.sumComm _ α).trans
    (((Equiv.ofInjective j hj).sumCongr (.refl _)).trans (.sumCompl (· ∈ range j)))
  exact ⟨{k : κ // k ∉ range j}, .ofFinite _, e, funext fun _ ↦ rfl⟩

/-- Joining two vectors along a bijection of indices preserves the volume. -/
lemma measurePreserving_sumElim_comp_symm {η : Type} [Fintype η] (e : η ⊕ B ≃ κ) :
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ (p.1 ⊕ᵥ p.2) ∘ e.symm) (volume.prod volume) := by
  classical
  exact (volume_measurePreserving_piCongrLeft (fun _ : η ⊕ B ↦ A) e.symm).symm.comp
    measurePreserving_sumElim

end New.Floors
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.GramFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The fibre measure of the Gram map

Let `J` be a hermitian involution of size `r` and `G = U(J)`. The Gram map sends a tuple of vectors,
the columns of a matrix `Y`, to the real coordinates (`New.gramCoords`) of the hermitian matrix
`T = Yᴴ J Y`.

* `New.LeGramFibre J E m`: the law of `g E` under the measure `m` on `G` is at most the fibre
  measure `dY / dT` on the tuples with the Gram matrix of `E`.
* `New.LeGramFibre.le_haar`, `New.leGramFibre_haar`: on the bases with Gram matrix `J`, which form
  the group `G`, the largest measure below the fibre measure is `vol U(r) / 2 ^ r` times the compact
  dual Haar measure `New.haarU J`, which is the `volume` of `U(J)`. Here `vol U(r)` is `New.volU r`.
* `New.LeGramFibre.append`, `New.LeGramFibre.append_vector`, `New.LeGramFibre.insert`: lower bounds
  for the fibre measure by choosing some vectors, moving them to a fixed position by an isometry,
  and choosing the others.

Notions from other files:
* `New.LeFibreMeasure μ ν π b l`: the measure `l` is at most the fibre measure of `μ / ν` for the
  map `π` over the point `b`.
* `New.gramCoords J Y`: the real coordinates of the hermitian matrix `Yᴴ J Y`; `New.hermOfReal t` is
  the hermitian matrix with coordinates `t`.
* `New.IsGramSection J V σ`: a differentiable section `σ` of the Gram map on the open set `V` of
  coordinates, with invertible values.
* `joinCols e (E₁, E₂)`, `joinCol e (E, v)`: the matrix with the columns of `E₁` and `E₂`, or of `E`
  and `v`, in the places given by `e`; `inclMatrix ℂ u` has the columns `e_{u k}`.

## Relation to the literature

Known result: the invariant measure `dY / dT` on tuples of vectors with a given Gram matrix. Source:
C. L. Siegel, Über die analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Filter _root_.Topology

variable {ι n n₁ n₂ : Type} [Fintype ι] [Fintype n] [Fintype n₁] [Fintype n₂]
  [DecidableEq ι] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {J : Matrix ι ι ℂ} [IsHermitianInvolution J]

/-! ### The fibre measure over `J` -/

variable (J) in
/-- The image of the measure `m` under `g ↦ g E` is at most the fibre measure `dY / dT` of the Gram
map on the tuples with the Gram matrix of `E`. -/
def LeGramFibre (E : Matrix ι n ℂ) (m : Measure (U J)) : Prop :=
  LeFibreMeasure volume volume (gramCoords J) (gramCoords J E)
    (m.map fun g : U J ↦ g.val.val * E)

omit [IsHermitianInvolution J] in
/-- For a section `σ` of the Gram map on `V`, the factor `γ = Y σ(T)⁻¹` depends continuously on
the matrix `Y` with Gram coordinates `T` in `V`. -/
theorem IsGramSection.continuousOn_mul_inv {V : Set (Matrix ι ι ℝ)}
    {σ : Matrix ι ι ℝ → Matrix ι ι ℂ} (hσ : IsGramSection J V σ) :
    ContinuousOn (fun Y : Matrix ι ι ℂ ↦ Y * (σ (gramCoords J Y))⁻¹) (gramCoords J ⁻¹' V) := by
  intro Y hY
  have h_inv : ContinuousAt (fun Z : Matrix ι ι ℂ ↦ Z⁻¹) (σ (gramCoords J Y)) :=
    continuousAt_matrix_inv _
      (NormedRing.inverse_continuousAt ((isUnit_iff_isUnit_det _).1 (hσ.isUnit hY)).unit)
  have h_section :=
    (hσ.differentiableAt hY).continuousAt.comp (continuous_gramCoords J).continuousAt
  exact (continuousAt_id.mul (h_inv.comp_of_eq h_section rfl)).continuousWithinAt

/-- A measure `m` on `U(J)` that is at most the fibre measure `dY / dT` of the Gram map on the bases
with Gram matrix `J` is at most `vol U(r) / 2 ^ r` times the compact dual Haar measure, which is
the `volume` of `U(J)`. Here `r` is the size of `J` and `vol U(r) = volU r`. -/
theorem LeGramFibre.le_haar {m : Measure (U J)} (h_fibre : LeGramFibre J (1 : Matrix ι ι ℂ) m) :
    m ≤ ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume := by
  -- Test against the indicator function of the open set `W` of the `γ σ(T)` with `γ` in an open
  -- set `O` and `T` in `V`; then use the outer regularity of Haar measure.
  obtain ⟨V, σ, hσ, h_base, hσ_base⟩ := exists_isGramSection J
  set c : ℝ≥0∞ := ENNReal.ofReal (volU (card ι) / 2 ^ card ι)
  have h_open (O : Set (U J)) (hO : IsOpen O) : m O ≤ c * volume O := by
    obtain ⟨O', hO', hO_eq⟩ := isClosedEmbedding_U.isInducing.isOpen_iff.1 hO
    let W : Set (Matrix ι ι ℂ) :=
      gramCoords J ⁻¹' V ∩ (fun Y ↦ Y * (σ (gramCoords J Y))⁻¹) ⁻¹' O'
    have hW : IsOpen W := hσ.continuousOn_mul_inv.isOpen_inter_preimage
      (hσ.isOpen.preimage (continuous_gramCoords J)) hO'
    let K : Matrix ι ι ℂ → ℝ≥0∞ := W.indicator fun _ ↦ 1
    have hK : Measurable K := measurable_const.indicator hW.measurableSet
    have h_slice (μ : Measure (U J)) (t : Matrix ι ι ℝ) (ht : t ∈ V) :
        ∫⁻ g : U J, K (g.val.val * σ t) ∂μ = μ O := by
      have h_pre : (fun g : U J ↦ g.val.val * σ t) ⁻¹' W = O := Set.ext fun g ↦ by
        simp [W, ← hO_eq, gramCoords_U_mul, hσ.gramCoords_eq ht, ht,
          mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (hσ.isUnit ht))]
      rw [← lintegral_indicator_one hO.measurableSet, ← h_pre]
      exact lintegral_congr fun g ↦ (Set.indicator_comp_right _).symm
    calc m O = ∫⁻ g : U J, K (g.val.val * 1) ∂m := by rw [← h_slice m _ h_base, hσ_base]
      _ = ∫⁻ Y, K Y ∂m.map (fun g : U J ↦ g.val.val * 1) := (lintegral_map hK (by fun_prop)).symm
      _ ≤ c * volume O := by
          refine h_fibre _ (hW.lowerSemicontinuous_indicator zero_le_one) _ ?_
          filter_upwards [eventually_smallSets_subset.2 (hσ.isOpen.mem_nhds h_base)]
            with S hS hS_open
          rw [(hσ.mono hS_open hS).lintegral_eq hK,
            setLIntegral_congr_fun hS_open.measurableSet fun t ht ↦ h_slice volume t (hS ht),
            setLIntegral_const, mul_assoc]
  have h_regular : (c • (volume : Measure (U J))).OuterRegular := .smul _ ofReal_ne_top
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [A.measure_eq_iInf_isOpen (c • volume)]
  exact le_iInf₂ fun O hAO ↦ le_iInf fun hO ↦ (measure_mono hAO).trans (h_open O hO)

/-- The measure `vol U(r) / 2 ^ r` times the compact dual Haar measure, which is the `volume` of
`U(J)`, is at most the fibre measure `dY / dT` of the Gram map on the bases with Gram matrix `J`
(`New.LeGramFibre`). Here `r` is the size of `J` and `vol U(r) = volU r`. -/
theorem leGramFibre_haar :
    LeGramFibre J (1 : Matrix ι ι ℂ) (ENNReal.ofReal (volU (card ι) / 2 ^ card ι) • volume) := by
  -- The products `g σ(T)` are coordinates near the bases with Gram matrix `J`, and the volume in
  -- them is `c` times the product of the Haar measure and `dT`.
  obtain ⟨V, σ, hσ, h_base, hσ_base⟩ := exists_isGramSection J
  set c : ℝ≥0∞ := ENNReal.ofReal (volU (card ι) / 2 ^ card ι)
  set T : Matrix ι ι ℝ := gramCoords J (1 : Matrix ι ι ℂ)
  have σ_meas : Measurable σ := hσ.measurable
  have h_gram : ∀ t ∈ V, ∀ g : U J, gramCoords J (g.val.val * σ t) = t := fun t ht g ↦
    (gramCoords_U_mul g _).trans (hσ.gramCoords_eq ht)
  have σ_cont : ContinuousAt σ T := (hσ.differentiableAt h_base).continuousAt
  have h_fibre : LeFibreMeasure volume volume (gramCoords J) T
      ((volume.withDensity fun _ : U J ↦ c).map fun g : U J ↦ g.val.val * σ T) := by
    refine .of_coordinates (ψ := fun t (g : U J) ↦ g.val.val * σ t) (w := fun _ _ ↦ c)
      (by fun_prop) (by fun_prop) measurable_const (hσ.isOpen.mem_nhds h_base)
      (fun t ht ↦ .of_forall fun g _ ↦ h_gram t ht g)
      (.of_forall fun g ↦ ⟨by fun_prop, continuousAt_const⟩) fun K hK ↦ ?_
    simp only [lintegral_const_mul' c _ ofReal_ne_top]
    exact (hσ.lintegral_eq hK).ge.trans (setLIntegral_le_lintegral _ _)
  rwa [withDensity_const, hσ_base] at h_fibre

/-! ### Choosing vectors in turn -/

omit [DecidableEq ι] [DecidableEq n] in
theorem sum_norm_sq_eq_re_trace (Y : Matrix ι n ℂ) :
    ∑ a : ι, ∑ b : n, ‖Y a b‖ ^ 2 = (Yᴴ * Y).trace.re := by
  simp [trace, mul_apply, Finset.sum_comm (s := (Finset.univ : Finset ι)), conj_mul',
    ← Complex.ofReal_pow]

omit [DecidableEq ι] in
/-- If the columns of `D` and `R` together form an orthonormal basis of `ℂ ^ ι`, then
`(M, x) ↦ D M + R x` preserves the volume. -/
theorem measurePreserving_mul_add_mul {D : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hD : Dᴴ * D = 1)
    (hR : Rᴴ * R = 1) (hDR : Dᴴ * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ D * p.1 + R * p.2 := by
  have hRD : Rᴴ * D = 0 := by simpa using congrArg conjTranspose hDR
  let f : (Matrix n₁ n ℂ × Matrix n₂ n ℂ) →ₗ[ℝ] Matrix ι n ℂ :=
    (mulLeftLinearMap n ℝ D).coprod (mulLeftLinearMap n ℝ R)
  have f_inj : Function.Injective f :=
    Function.LeftInverse.injective (g := fun y ↦ (Dᴴ * y, Rᴴ * y)) fun p ↦ by
      simp [f, Matrix.mul_add, ← Matrix.mul_assoc, hD, hR, hDR, hRD]
  have h_gram (p : Matrix n₁ n ℂ × Matrix n₂ n ℂ) : (f p)ᴴ * f p = p.1ᴴ * p.1 + p.2ᴴ * p.2 := by
    simp [f, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ,
      ← Matrix.mul_assoc Rᴴ, hD, hR, hDR, hRD]
  have : IsAddHaarMeasure (volume : Measure (Matrix n₁ n ℂ × Matrix n₂ n ℂ)) :=
    prod.instIsAddHaarMeasure _ _
  refine HasGaussianIntegral.measurePreserving (f.linearEquivOfInjective f_inj ?_) fun p ↦ ?_
  · simp [Module.finrank_matrix, ← h_card, add_mul]
  · simp [sum_norm_sq_eq_re_trace, h_gram]

/-- Coordinates adapted to the Gram products with `E`. If the columns of `J E` and `R` form an
orthonormal basis, then `(M, x) ↦ J E M + R x` preserves the volume. -/
theorem measurePreserving_mul_mul_add_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ} (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι) :
    MeasurePreserving fun p : Matrix n₁ n ℂ × Matrix n₂ n ℂ ↦ J * E * p.1 + R * p.2 := by
  have h_adj : (J * E)ᴴ = Eᴴ * J := by rw [conjTranspose_mul, IsHermitianInvolution.isHermitian.eq]
  refine measurePreserving_mul_add_mul ?_ hR (by rwa [h_adj]) h_card
  simp [h_adj, Matrix.mul_assoc, ← Matrix.mul_assoc J, IsHermitianInvolution.mul_self, hE]

/-- The fibre measure of the products with `E`. Let `J` be a hermitian involution, and suppose the
columns of `J E` and `R` form an orthonormal basis. Then the image `l` of Lebesgue measure under
`x ↦ J E M + R x` is at most the fibre measure of `y ↦ Eᴴ J y` over `M` (`New.LeFibreMeasure`). That
is, take a lower semicontinuous `K ≥ 0` with `∫_{Eᴴ J y ∈ S} K dy ≤ C·vol(S)` for all open `S` near
`M`; then `∫ K dl ≤ C`. -/
theorem leFibreMeasure_conjTranspose_mul_mul {E : Matrix ι n₁ ℂ} {R : Matrix ι n₂ ℂ}
    (hE : Eᴴ * E = 1)
    (hR : Rᴴ * R = 1) (h_orth : Eᴴ * J * R = 0) (h_card : card n₁ + card n₂ = card ι)
    (M : Matrix n₁ n ℂ) :
    LeFibreMeasure volume volume (fun y : Matrix ι n ℂ ↦ Eᴴ * J * y) M
      (volume.map fun x : Matrix n₂ n ℂ ↦ J * E * M + R * x) := by
  have h_proj (t : Matrix n₁ n ℂ) (x : Matrix n₂ n ℂ) : Eᴴ * J * (J * E * t + R * x) = t := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, h_orth, Matrix.mul_assoc _ J J,
      IsHermitianInvolution.mul_self, hE]
  exact .of_measurePreserving (measurePreserving_mul_mul_add_mul hE hR h_orth h_card)
    (by fun_prop) h_proj fun _ ↦ Continuous.continuousAt (by fun_prop)

/-- Choosing `g` with law `m` and completing `g E₁` by further columns with the Lebesgue measure, in
the places given by `e` (`joinCols`), is the same as completing `E₁` first and then moving all
columns by `g`. -/
theorem map_joinCols_prod_volume (e : n₁ ⊕ n₂ ≃ n) (E₁ : Matrix ι n₁ ℂ) (m : Measure (U J))
    [SFinite m] :
    (volume.prod (m.map fun g : U J ↦ g.val.val * E₁)).map
        (fun p : Matrix ι n₂ ℂ × Matrix ι n₁ ℂ ↦ joinCols e p.swap) =
      (m.prod volume).map fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2) := by
  refine ext_of_lintegral _ fun K hK ↦ ?_
  rw [lintegral_map hK (by fun_prop), lintegral_prod_symm' _ (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), lintegral_map hK (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  -- For fixed `g`, substitute `g y` for the further columns `y`.
  refine lintegral_congr fun g ↦ ?_
  have h_subst : ∫⁻ y : Matrix ι n₂ ℂ, K (joinCols e (g.val.val * E₁, g.val.val * y)) =
      ∫⁻ y : Matrix ι n₂ ℂ, K (joinCols e (g.val.val * E₁, y)) :=
    (measurePreserving_U_mul g).lintegral_comp
      (f := fun y : Matrix ι n₂ ℂ ↦ K (joinCols e (g.val.val * E₁, y))) (by fun_prop)
  simp only [mul_joinCols, Prod.swap_prod_mk, h_subst]

omit [DecidableEq n₁] [IsHermitianInvolution J] in
/-- Let `E = joinCols e (E₁, E₂)` have the columns of `E₁` and `E₂`. If `m'` is carried by the
elements that fix `E₁`, then the law of `g (E₁, g' E₂)` under `m × m'` is the law of `g E` under
the convolution `m ∗ₘ m'`. -/
theorem map_mul_joinCols_prod_eq_map_mconv {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ}
    {E₂ : Matrix ι n₂ ℂ} (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)}
    [SFinite m] [SFinite m'] (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    (m.prod (m'.map fun g : U J ↦ g.val.val * E₂)).map
        (fun p : U J × Matrix ι n₂ ℂ ↦ p.1.val.val * joinCols e (E₁, p.2)) =
      (m ∗ₘ m').map fun g : U J ↦ g.val.val * E := by
  have h_prod : m.prod (m'.map fun g : U J ↦ g.val.val * E₂) =
      (m.prod m').map (Prod.map id fun g : U J ↦ g.val.val * E₂) := by
    rw [← map_prod_map _ _ measurable_id (by fun_prop), m.map_id]
  have h_ae : ∀ᵐ p : U J × U J ∂m.prod m',
      p.1.val.val * joinCols e (E₁, p.2.val.val * E₂) = (p.1 * p.2).val.val * E :=
    (quasiMeasurePreserving_snd.ae h_fix).mono fun p hp ↦ by
      simp [← hE, mul_joinCols, Matrix.mul_assoc, hp]
  rw [h_prod, Measure.map_map (by fun_prop) (by fun_prop), mconv,
    Measure.map_map (by fun_prop) measurable_mul]
  exact map_congr h_ae

/-- Choosing vectors in turn. Let the tuple `E = joinCols e (E₁, E₂)` consist of `E₁` and `E₂`, in
the places given by `e`. Suppose that the law of `g E₁` under `m` is at most the fibre measure of
the Gram map (`New.LeGramFibre`), that `m'` is carried by the elements that fix `E₁`, and that the
law of `g' E₂` under `m'` is at most the fibre measure (`New.LeFibreMeasure`) of the map that sends
`y` to the products `E₁ᴴ J y` and to the coordinates `gramCoords J y` of its Gram matrix. Then the
law of `g g' E` is at most the fibre measure of the Gram map over the Gram matrix of `E`. -/
theorem LeGramFibre.append {E : Matrix ι n ℂ} {E₁ : Matrix ι n₁ ℂ} {E₂ : Matrix ι n₂ ℂ}
    (e : n₁ ⊕ n₂ ≃ n) (hE : joinCols e (E₁, E₂) = E) {m m' : Measure (U J)} [SFinite m]
    [SFinite m'] (h_first : LeGramFibre J E₁ m)
    (h_rest : LeFibreMeasure volume volume
      (fun y : Matrix ι n₂ ℂ ↦ (E₁ᴴ * J * y, gramCoords J y)) (E₁ᴴ * J * E₂, gramCoords J E₂)
      (m'.map fun g : U J ↦ g.val.val * E₂))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E₁ = E₁) :
    LeGramFibre J E (m ∗ₘ m') := by
  -- The Gram matrix consists of `π₁`, the Gram matrix of the first columns, and of `π₂`, the
  -- other two blocks. Take the fibre of `π₁`, and on it the fibre of `π₂`.
  let split (Y : Matrix ι n ℂ) : Matrix ι n₁ ℂ × Matrix ι n₂ ℂ := (joinCols e).symm Y
  let π₁ (Y : Matrix ι n ℂ) : Matrix n₁ n₁ ℝ := gramCoords J (split Y).1
  let π₂ (Y : Matrix ι n ℂ) : Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ :=
    ((split Y).1ᴴ * J * (split Y).2, gramCoords J (split Y).2)
  let move (p : U J × Matrix ι n₂ ℂ) : Matrix ι n ℂ := p.1.val.val * joinCols e (E₁, p.2)
  have split_cont : Continuous split := (joinCols e).symm.continuous_of_finiteDimensional
  have π₂_cont : Continuous π₂ := by fun_prop
  have h₁ : LeFibreMeasure volume volume π₁ (gramCoords J E₁) ((m.prod volume).map move) := by
    have join_vol : MeasurePreserving (fun p : Matrix ι n₂ ℂ × Matrix ι n₁ ℂ ↦ joinCols e p.swap)
        (volume.prod volume) := (measurePreserving_joinCols e).comp measurePreserving_swap
    rw [← map_joinCols_prod_volume, ← join_vol.map_eq]
    exact h_first.map_prod join_vol.measurable (fun y ↦ by fun_prop) (by fun_prop)
      (by simp [π₁, split])
  have h_law : (m.prod (m'.map fun g : U J ↦ g.val.val * E₂)).map move =
      (m ∗ₘ m').map fun g : U J ↦ g.val.val * E := map_mul_joinCols_prod_eq_map_mconv e hE h_fix
  -- The products in `π₂` do not change when all columns are moved by `g`.
  have h₂ : LeFibreMeasure ((m.prod volume).map move) volume π₂ (E₁ᴴ * J * E₂, gramCoords J E₂)
      ((m ∗ₘ m').map fun g : U J ↦ g.val.val * E) := by
    rw [← h_law]
    refine h_rest.map_prod (by fun_prop) (fun g ↦ by fun_prop) π₂_cont.measurable fun g y ↦ ?_
    simp only [π₂, split, move, mul_joinCols, LinearEquiv.symm_apply_apply, gramCoords_U_mul,
      U.gram_invariant]
  obtain ⟨φ, φ_vol, φ_apply⟩ :
      ∃ φ : Matrix n n ℝ ≃ₜ Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ,
      MeasurePreserving φ ∧ ∀ t : Matrix n n ℝ, φ t = (t.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl),
        (hermOfReal t).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr),
        t.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) :=
    exists_measurePreserving_hermBlocks e
  have φ_gram (Y : Matrix ι n ℂ) : (π₁ Y, π₂ Y) = φ (gramCoords J Y) := by
    rw [φ_apply, hermOfReal_gramCoords IsHermitianInvolution.isHermitian]
    simp [π₁, π₂, split, joinCols, gramCoords, skewCoords, mul_apply, ← ext_iff]
  have h_base : (gramCoords J E₁, E₁ᴴ * J * E₂, gramCoords J E₂) = φ (gramCoords J E) := by
    simp only [← φ_gram, ← hE, π₁, π₂, split, LinearEquiv.symm_apply_apply]
  have h_both : LeFibreMeasure volume (volume.prod volume) (fun Y ↦ φ (gramCoords J Y))
      (φ (gramCoords J E)) ((m ∗ₘ m').map fun g : U J ↦ g.val.val * E) := by
    simpa only [h_base, φ_gram] using h₁.trans h₂ π₂_cont
  have : BorelSpace (Matrix n₁ n₁ ℝ × Matrix n₁ n₂ ℂ × Matrix n₂ n₂ ℝ) := Prod.borelSpace
  simpa only [LeGramFibre, Function.comp_def, φ.symm_apply_apply] using
    h_both.comp_homeomorph φ.symm (φ_vol.symm φ.toMeasurableEquiv)

/-- Choosing one more vector `v`: the case of `New.LeGramFibre.append` in which the second tuple
has one member. Suppose that the law of `g E` under `m` is at most the fibre measure of the Gram
map, that `m'` is carried by the elements that fix `E`, and that the law of `g v` under `m'` is at
most the fibre measure of the map that sends `y` to the vector `Eᴴ J y` and the number `y* J y`.
Then the law of `g (E, v)` under `m ∗ m'` is at most the fibre measure of the Gram map, `(E, v)`
having its columns in the places given by `e`. -/
theorem LeGramFibre.append_vector {E : Matrix ι n₁ ℂ} {v : ι → ℂ} (e : n₁ ⊕ Unit ≃ n)
    {m m' : Measure (U J)} [SFinite m] [SFinite m'] (h_first : LeGramFibre J E m)
    (h_next : LeFibreMeasure volume volume
      (fun y : ι → ℂ ↦ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re)) (Eᴴ *ᵥ J *ᵥ v, (star v ⬝ᵥ J *ᵥ v).re)
      (m'.map fun g : U J ↦ g.val.val *ᵥ v))
    (h_fix : ∀ᵐ g : U J ∂m', g.val.val * E = E) :
    LeGramFibre J (joinCol e (E, v)) (m ∗ₘ m') := by
  -- Carry `h_next` from vectors to matrices with one column (`toCol`), and from pairs of a vector
  -- and a number to the two blocks of the Gram matrix (`toCorner`).
  have h_col (A : Matrix ι ι ℂ) (y : ι → ℂ) : A * toCol ι ℂ y = toCol ι ℂ (A *ᵥ y) := rfl
  have h_comm (y : ι → ℂ) : toCorner n₁ (Eᴴ *ᵥ J *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re) =
      (Eᴴ * J * toCol ι ℂ y, gramCoords J (toCol ι ℂ y)) := by
    have h_real : (star y ⬝ᵥ J *ᵥ y).im = 0 :=
      IsHermitianInvolution.isHermitian.im_star_dotProduct_mulVec_self y
    have h_norm : ((toCol ι ℂ y)ᴴ * J * toCol ι ℂ y) () () = star y ⬝ᵥ J *ᵥ y := by
      rw [Matrix.mul_assoc, h_col]
      simp [mul_apply, dotProduct]
    rw [toCorner_apply, mulVec_mulVec]
    refine Prod.ext rfl (Matrix.ext fun _ _ ↦ ?_)
    simp [gramCoords, skewCoords, h_norm, h_real]
  have h_moved : LeFibreMeasure volume volume
      ((fun y ↦ (Eᴴ * J * y, gramCoords J y)) ∘ toCol ι ℂ)
      (Eᴴ * J * toCol ι ℂ v, gramCoords J (toCol ι ℂ v)) (m'.map fun g ↦ g.val.val *ᵥ v) := by
    rw [← h_comm]
    exact (h_next.comp_homeomorph _ measurePreserving_toCorner).congr (.of_forall h_comm)
  refine h_first.append (E₂ := toCol ι ℂ v) e rfl ?_ h_fix
  simpa (disch := fun_prop) only [(measurePreserving_toCol ι ℂ).map_eq, Measure.map_map, h_col,
    Function.comp_def] using h_moved.map (by fun_prop) (by fun_prop) (by fun_prop)

omit [IsHermitianInvolution J] in
/-- For the empty tuple `E`, the law of `g E` under the unit mass at the identity of `U(J)` is at
most the fibre measure of the Gram map. -/
theorem leGramFibre_dirac [IsEmpty n] (E : Matrix ι n ℂ) : LeGramFibre J E (dirac 1) := by
  have h_vol : MeasurePreserving (fun _ : Matrix n n ℝ × Unit ↦ E) (volume.prod (dirac ())) :=
    ⟨measurable_const,
      by simp [volume_eq_dirac_of_isEmpty E, volume_eq_dirac_of_isEmpty (gramCoords J E)]⟩
  have h_fibre : LeFibreMeasure volume volume (gramCoords J) (gramCoords J E)
      ((dirac () : Measure Unit).map fun _ ↦ E) :=
    .of_measurePreserving h_vol (by fun_prop) (fun _ _ ↦ Subsingleton.elim _ _)
      fun _ ↦ continuousAt_const
  simpa [LeGramFibre] using h_fibre

/-- The bijection from `p` and one more point onto `q = p ∪ {j}`, for `j` outside `p`: the point
goes to `j`. -/
def subtypeInsertEquiv {α : Type} {p q : α → Prop} {j : α} (hj : ¬p j)
    (hq : ∀ i : α, q i ↔ p i ∨ i = j) : Subtype p ⊕ Unit ≃ Subtype q :=
  .ofBijective (Sum.elim (fun i ↦ ⟨i, (hq i).2 (.inl i.2)⟩) fun _ ↦ ⟨j, (hq j).2 (.inr rfl)⟩) <| by
    simp only [Function.Bijective, Function.Injective, Function.Surjective, Sum.forall,
      Sum.exists, Subtype.forall, Subtype.exists, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq]
    grind

/-- Choosing one more basis vector, `inclMatrix ℂ Subtype.val` being the matrix with the columns
`e_i` for the `i` in a set of indices. Let `p` be a set of indices, `j` an index outside it and
`q = p ∪ {j}`. Let the law of `g (e_i)_{i ∈ p}` under `m` be at most the fibre measure of the Gram
map. Let `m'` be carried by the elements that fix these `e_i`, and let the law of `g e_j` under
`m'` be at most the fibre measure of the `J`-products of a vector `y` with them and with itself.
Then the law of `g (e_i)_{i ∈ q}` under `m ∗ m'` is at most the fibre measure of the Gram map. -/
theorem LeGramFibre.insert {p q : ι → Prop} [DecidablePred p] [DecidablePred q] {j : ι}
    (hj : ¬p j) (hq : ∀ i : ι, q i ↔ p i ∨ i = j) {m m' : Measure (U J)} [SFinite m] [SFinite m']
    (h_first : LeGramFibre J (inclMatrix ℂ (Subtype.val : Subtype p → ι)) m)
    (h_next : LeFibreMeasure volume volume
      (fun y : ι → ℂ ↦ (fun i : Subtype p ↦ (J *ᵥ y) i, (star y ⬝ᵥ J *ᵥ y).re))
      (fun i : Subtype p ↦ J i j, (J j j).re) (m'.map fun g : U J ↦ g.val.val *ᵥ Pi.single j 1))
    (h_fix : ∀ᵐ g : U J ∂m', ∀ i k : ι, p k → g.val.val i k = (1 : Matrix ι ι ℂ) i k) :
    LeGramFibre J (inclMatrix ℂ (Subtype.val : Subtype q → ι)) (m ∗ₘ m') := by
  set E : Matrix ι (Subtype p) ℂ := inclMatrix ℂ Subtype.val
  have h_join :
      joinCol (subtypeInsertEquiv hj hq) (E, Pi.single j 1) = inclMatrix ℂ Subtype.val := by
    ext i k
    obtain ⟨k | ⟨⟩, rfl⟩ := (subtypeInsertEquiv hj hq).surjective k
    · exact joinCol_inl ..
    · exact (joinCol_inr ..).trans (Pi.single_apply j 1 i)
  have h_products (y : ι → ℂ) : Eᴴ *ᵥ y = fun i : Subtype p ↦ y i :=
    funext fun i ↦ by simp [E, inclMatrix, mulVec, dotProduct, one_apply]
  rw [← h_join]
  refine h_first.append_vector _ ?_ (h_fix.mono fun g hg ↦
    (mul_inclMatrix g.val.val _).trans (Matrix.ext fun i k ↦ hg i k k.2))
  -- `mulVec_mulVec` would merge `Eᴴ` and `J` before `h_products` applies.
  simpa [h_products, -mulVec_mulVec] using h_next

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.PrincipalIdeles
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isDualFamily_ratAdeles _root_.GRHReadable.New.isDualFamily_ratMatrices _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal ideles and a majorant on the complex torus

* `New.principalAdeleUnits`: the principal ideles, a discrete subgroup of the units of the adele
  ring.
* `New.integrable_prod_inv_one_add_log_sq`: `∏ x, (1 + (log |a x|) ^ 2)⁻¹` is integrable for Haar
  measure on `(ι → ℂ)ˣ`; it serves as a majorant at the infinite places.

Notions from other files:

* `New.CMType E`: E is a CM number field with, for each infinite place, a chosen complex embedding
  inducing it.
* `New.toAdele`: the diagonal embedding of E in its adeles, given at the infinite places by the
  chosen embeddings.
* `New.ratAdeles E`: the image of E under `New.toAdele`, a lattice in the adeles.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex

variable (E : Type*) {ι : Type*} [Field E] [CMType E]

/-- For a CM field E, the principal ideles, that is the image of E^× in the units of the adele ring,
form a discrete subgroup: they map into the discrete set `New.ratAdeles E`, the image of E in the
adeles. -/
instance instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits : DiscreteTopology (principalAdeleUnits E) := by
  -- The principal ideles lie in the preimage of the discrete set of rational adeles.
  have h_rat : IsDiscrete (ratAdeles E : Set (𝔸 E)) :=
    ⟨isCovolOneLattice_ratAdeles.toDiscreteTopology⟩
  have h_subset :
      (principalAdeleUnits E : Set (𝔸 E)ˣ) ⊆ Units.val ⁻¹' (ratAdeles E : Set (𝔸 E)) := by
    simp [principalAdeleUnits, ratAdeles, Set.range_subset_iff]
  have h_discrete : IsDiscrete (Units.val ⁻¹' (ratAdeles E : Set (𝔸 E))) :=
    h_rat.preimage (by fun_prop) Units.val_injective
  exact (h_discrete.mono h_subset).to_subtype

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteMultiplier
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- If `u` saturates `b`, then `New.glMultiplier` of the transpose of `b` is also `χ_f (det u)`. -/
lemma IsSaturating.glMultiplier_transpose (h : IsSaturating (Ô E).matrix b u)
    (h_transpose : b'.val = bᵀ) : glMultiplier b' = chiFin u.det := by
  have hb' : b' = transposeGL b := Units.ext h_transpose
  rw [hb', glMultiplier_transposeGL, h.glMultiplier_eq]

/-! ### The multiplier on the finite unitary group -/

end New

namespace New.stdLattice

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Fock model of the Weil representation of U(ε) at a real place

For signs ε : ι → {±1}, this file builds the Fock model of the Weil representation of the unitary
group U(ε) = `New.USign` ε. The polynomial vectors v_P(x) = P(ζ(x)) exp(−|x|²/2), where ζ =
`New.Fock.holomorphicCoord` ε conjugates the positive coordinates, lie in the Fock space. Products
along splittings of the coordinates and over real places are compatible with polynomial vectors.

## Main definitions and results

* `New.Fock.realMultiplier`, `New.Fock.norm_realMultiplier_le`: the multiplier of the Weil
  representation, the conjugate of the negative minor, is bounded by ‖u‖^{|ι|}.
* `New.Fock.realAction`: the unitary group `U(ε)` acts on the datum in the sense of
  `New.Heisenberg.MultiplierAction`, with multiplier `New.Fock.realMultiplier` (the conjugate
  determinant of the negative block) and cocycle `1`.
* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the space, the Weil representation of U(ε), the Heisenberg action, the
  vacuum, the inner product.
* `New.Fock.polyVector`: the vector v_P(x) = P(ζ(x)) exp(−|x|²/2) of a polynomial P. It lies in the
  Fock space because derivatives of the Heisenberg action on the vacuum produce all polynomials.
* `New.Fock.polyVector_injective`: P ↦ v_P is injective.
* `New.Fock.piTensor`: the product of a family indexed by `T` (the real places), a vector on
  `T × ι`; it is compatible with polynomials and inner products.
* `New.Fock.blockU`, `New.Fock.realWeil_piTensor`: block diagonal unitary matrices act factor by
  factor.

Notions from other files:
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.
* `New.Fock.normalizedVolume`: Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`.
* `New.principalMinor`: the determinant of the block of a square matrix on the indices that
  satisfy a condition.
* `New.Heisenberg.IsVacuum.modelSubmodule`: The complex subspace of integrable functions v on W
  satisfying the reproducing identity v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y) for every x, where β is the
  bicharacter, e the vacuum and μ the measure.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

/-!
## The real Heisenberg datum and creation and annihilation operators

* `New.Fock.realHeisenberg`, `New.Fock.realVac`: the bicharacter β(x,y) = exp(i Im y*εx) on ℂ^ι and
  the Gaussian exp(−|x|²/2).
* `New.Fock.posProj`, `New.Fock.holomorphicCoord`: the projection on the coordinates of sign +1, and
  the map that conjugates these coordinates.
* `New.Fock.raiseOp`, `New.Fock.lowerOp`, `New.Fock.glOp`: the operators A_a, B_b on polynomials
  (one multiplies by the variable, the other differentiates, according to the sign) and A_a B_b.
-/

/-!
## Positive and negative projections and the real multiplier

Matrix facts for the unitary group U(ε) = `New.USign` ε of the diagonal matrix of signs ε.
P₊ = `New.Fock.posProj` ε is the projection on the positive coordinates, and P₋ = 1 − P₊ the
projection on the negative coordinates.

* `New.Fock.signMatrix_eq_posProj_sub`: the matrix of signs is P₊ − P₋.
* `New.Fock.principalMinor_sign_eq_det`: the minor on the negative indices is det(P₊ + P₋u).
* `New.Fock.norm_realMultiplier_le`: the multiplier, the conjugate of that minor, is at most
  ‖u‖^{|ι|}.
-/

/-!
## The Gaussian vacuum

* `New.Fock.beta_mul_realVac`: the translated Gaussian is the reproducing kernel `exp (ζ(y)* ζ(x))`
  times two Gaussians, where `ζ = New.Fock.holomorphicCoord ε` conjugates the positive coordinates.
* `New.Fock.integral_exp_holomorphicCoord`: the reproducing formula for exponentials, a Gaussian
  integral.
* `New.Fock.isVacuum_realVac`: the Gaussian is a vacuum, by these two formulas.
-/

namespace New.Fock

/-!
## Unitary action on the real Heisenberg datum and sums of data

* `New.Fock.realCoordSum`: a splitting of the index set splits the datum and the Gaussian.
* `New.Fock.realAction`: the unitary group U(ε) acts on the datum, with multiplier
  `New.Fock.realMultiplier` and trivial cocycle; the cocycle identity is
  `New.Fock.realMultiplier_mul_integral_eq_one`, a Gaussian integral on ℂ^ι × ℂ^ι.
-/

/-!
## Fock space and polynomial vectors

* `New.Fock.fockSpace`, `New.Fock.realWeil`, `New.Fock.realHeisenbergOp`, `New.Fock.vacVector`,
  `New.Fock.fockInner`: the Fock space, the Weil representation of U(ε) and the Heisenberg action
  on it, the vacuum, the inner product.
* `New.Fock.polyVector`, `New.Fock.polyVector_injective`: the vector v_P of a polynomial P, and
  P ↦ v_P is injective.
* `New.Fock.hasDerivAt_realHeisenbergOp`: the derivative of t ↦ `New.Fock.realHeisenbergOp`(tv)v_P
  at 0 is v_Q, where Q is `New.Fock.heisenbergDeriv` ε v P.
-/

section FockSpace

open _root_.Complex _root_.MvPolynomial _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

/-! ### The Fock space and its operators -/

/-! ### Differentiating the Heisenberg action -/

/-! ### The polynomial vectors -/

end FockSpace

/-!
## Tensor products over coordinate splittings and real places

* `New.Fock.realBoxProd`: the product of two vectors along a splitting `ι₁ ⊕ ι₂ ≃ ι` of the
  coordinates; on polynomial vectors it multiplies the polynomials
  (`New.Fock.realBoxProd_polyVector`).
* `New.Fock.piTensor`: the product of a family of Fock vectors indexed by a finite type `T`, a
  vector on `T × ι`; `New.Fock.blockU` and `New.Fock.realWeil_piTensor`: block diagonal unitary
  matrices act on such products factor by factor.
-/

section FockTensor

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Function _root_.Fintype

variable {ι : Type _} [Fintype ι] [DecidableEq ι] {ε}
  {ι₁ ι₂ T : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype T]
  [DecidableEq T] {ε₁ ε₂} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (u : T → USign ε)
  (v : T → fockSpace ε)

/-- For signs ε : ι → ℤˣ and coordinates split by a bijection e : ι₁ ⊕ ι₂ ≃ ι under which ε becomes
the signs ε₁ : ι₁ → ℤˣ on ι₁ and ε₂ : ι₂ → ℤˣ on ι₂ (`he`), the bounded bilinear map sending two
Fock vectors c₁, c₂ to their external product x ↦ c₁(x ∘ e ∘ inl) c₂(x ∘ e ∘ inr) in the Fock
space of ε. -/
def realBoxProd : fockSpace ε₁ →L[ℂ] fockSpace ε₂ →L[ℂ] fockSpace ε := (realCoordSum he).tmul

attribute [local simp] _root_.GRHReadable.New.Fock.pi_normalizedVolume
/-- For the splitting e : ι₁ ⊕ ι₂ ≃ ι and signs ε : ι → ℤˣ, ε₁ : ι₁ → ℤˣ, ε₂ : ι₂ → ℤˣ with ε ∘
e = ε₁ ⊕ᵥ ε₂ (`he`), `New.Fock.realBoxProd` sends the Fock vectors of a polynomial P in the
variables ι₁ and a polynomial Q in the variables ι₂ to the Fock vector of the product of P and Q,
each renamed into the variables ι along e. -/
lemma realBoxProd_polyVector (P : MvPolynomial ι₁ ℂ) (Q : MvPolynomial ι₂ ℂ) :
    realBoxProd he (polyVector ε₁ P) (polyVector ε₂ Q) =
      ↑(rename (e ∘ inl) P * rename (e ∘ inr) Q) := by
  ext x
  have h_sign : (∀ i, ε (e (inl i)) = ε₁ i) ∧ ∀ i, ε (e (inr i)) = ε₂ i := by
    simpa using congrFun he
  -- By `tmul_apply` the left side is a product of values; split the sums over `ι` along `e`, and
  -- the Gaussian factors multiply.
  simp [realBoxProd, reindex_equiv e, h_sign, tmul_apply, holomorphicCoord_eq, realVac, dotProduct,
    comp_def, eval_rename, add_div, exp_add]
  ring!

end FockTensor

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.WeightedNorms
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moments on Fock space, approximation by polynomial vectors, bounds for functionals

The Fock space `New.Fock.fockSpace` consists of functions on ℂ^ι reproduced by the Gaussian. This
file defines weighted L¹ norms ∫ (1 + ‖y‖)^N |v y| dy on it, with values in [0, ∞], and proves
growth estimates that justify integrals and limits at the real places. Vectors whose moments are all
finite are approximated in all these norms by polynomial vectors. A functional controlled by its
differences under short Heisenberg translations is then bounded by moments.

## Main definitions and results

* `New.Fock.fockMoment`: the weighted L¹ norm ∫ (1 + ‖y‖)^N |v y| dy, with values in [0, ∞];
  `New.Exchange.IsSchwartzVector`: all these norms are finite (a Schwartz vector).
* `New.Fock.fockMoment_realHeisenbergOp_le`, `New.Fock.fockMoment_realWeil_le`,
  `New.Fock.fockMoment_integral_le`: bounds under the Heisenberg translations
  `New.Fock.realHeisenbergOp`, the Weil representation `New.Fock.realWeil`, and integrals of
  vectors.
* `New.Fock.fockMoment_polyVector_ne_top`, `New.Fock.exists_tendsto_fockMoment`: the vectors
  polynomial times Gaussian (`New.Fock.polyVector`) have finite norms, and approximate in all norms
  at once every vector whose norms are finite.
* `New.Fock.exists_norm_realHeisenbergOp_polyVector_le`: for a functional ℓ controlled by its
  differences under translations of size at most t ≤ 1, the value at the translate by z of a
  polynomial vector is at most C ‖ℓ‖ tᴺ (1 + ‖z‖)ᴺ.
* `New.Fock.exists_enorm_le_mul_fockMoment_of_norm_sub_le`: the bound ‖ℓ v‖ ≤ C ‖ℓ‖ tᴺ times the
  N-th moment of v, for every vector v.

Notions from other files:
* `New.Fock.fockSpace`: the Fock space of integrable functions c on ℂ^ι with c(x) = ∫ c(y) β(y,x)
  e(x−y) dy, where e is the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.realHeisenberg`: For signs ε, the Heisenberg datum on ℂ^ι given by the continuous
  unit-modulus bicharacter β(x,y) = exp((y*εx − x*εy)/2) = exp(i Im y*εx).
* `New.Fock.realHeisenbergOp` y: the Heisenberg translation c ↦ (z ↦ β(y,z) c(z − y)) on the Fock
  space.
* `New.Fock.vacVector`: the Gaussian `New.Fock.realVac` as a vector of the Fock space.
* `New.Fock.holomorphicCoord` ε x: the holomorphic coordinates of x, x̄ᵢ where εᵢ = 1 and xᵢ
  otherwise.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` for sources.
-/

/-!
## Moments, Schwartz vectors and polynomial approximation

The common device: a vector v is the integral of the translates of the vacuum weighted by v.
-/

namespace New.Fock

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.Matrix.Norms.Operator _root_.Complex _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Real

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {ε : ι → ℤˣ} (N : ℕ) (c : ℂ) (v : fockSpace ε)
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {F : Y → fockSpace ε}

/-! ### The weighted norms -/

lemma fockMoment_smul : fockMoment N (c • v) = ‖c‖ₑ * fockMoment N v := by
  simp [fockMoment, mul_comm, ← lintegral_const_mul', ← mul_assoc]

variable {v}

/-! ### Functionals, polynomial vectors and integrals -/

/-- A bounded functional `ℓ` that is at most `S (1 + ‖z‖)ᴺ` on the translate of the vacuum by `z`,
for all `z`, is at most `S` times the `N`-th moment on every vector `v`. The bound is stated in [0,
∞], so no finiteness is assumed. -/
lemma enorm_le_mul_fockMoment {S : ℝ} {ℓ : fockSpace ε →L[ℂ] ℂ}
    (h_bound : ∀ z : ι → ℂ, ‖ℓ (realHeisenbergOp z vacVector)‖ / (1 + ‖z‖) ^ N ≤ S) :
    ‖ℓ v‖ₑ ≤ ENNReal.ofReal S * fockMoment N v := by
  -- Write `ℓ v = ∫ v z • ℓ (realHeisenbergOp z vacVector)` and bound the integrand by `h_bound`.
  have h_le (z : ι → ℂ) : ‖ℓ (realHeisenbergOp z vacVector)‖ ≤ S * (1 + ‖z‖) ^ N :=
    (div_le_iff₀ (by positivity)).mp (h_bound z)
  calc
    ‖ℓ v‖ₑ ≤ ∫⁻ z, .ofReal ‖v z‖ * .ofReal (S * (1 + ‖z‖) ^ N) ∂normalizedVolume ι := by
      grw [map_eq_integral, enorm_integral_le_lintegral_enorm, ← h_le]
      simp
    _ = .ofReal S * fockMoment N v := by
      rw [fockMoment_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp (disch := bound) [ENNReal.ofReal_mul', mul_comm, mul_left_comm]

/-- Let `F` be almost everywhere strongly measurable, with finite lower integral of every moment of
`F t`. Then `F` is Bochner integrable and its integral has all moments finite. -/
lemma isSchwartzVector_integral (hF_meas : AEStronglyMeasurable F ν)
    (h_fin : ∀ N : ℕ, ∫⁻ y : Y, fockMoment N (F y) ∂ν ≠ ⊤) :
    Integrable F ν ∧ Exchange.IsSchwartzVector (integral ν F) := by
  -- The moment of order 0 is the L¹ norm, so order 0 gives integrability.
  have h_int : Integrable F ν :=
    ⟨hF_meas, hasFiniteIntegral_iff_enorm.mpr (by simpa [fockMoment_zero] using (h_fin 0).lt_top)⟩
  exact ⟨h_int, fun N ↦ ne_top_of_le_ne_top (h_fin N) (fockMoment_integral_le N)⟩

/-- Let `F y` be Fock vectors (for signs `η` on `κ`) whose moment of order `N'` is at most
`C (1 + ‖y‖) ^ N`. Then `∫ fockMoment N' (v y • F y) dy` is at most `C` times the moment of order
`N` of `v`. -/
lemma lintegral_fockMoment_smul_le {κ : Type*} [Fintype κ] [DecidableEq κ] {η : κ → ℤˣ}
    {F : (ι → ℂ) → fockSpace (ι := κ) η} {N N' : ℕ} {C : ENNReal}
    (h_growth : ∀ y : ι → ℂ, fockMoment N' (F y) ≤ C * (1 + ‖y‖ₑ) ^ N) :
    ∫⁻ y : ι → ℂ, fockMoment N' (v y • F y) ∂normalizedVolume ι ≤ C * fockMoment N v := by
  calc
    _ ≤ ∫⁻ y : ι → ℂ, ‖v y‖ₑ * (C * (1 + ‖y‖ₑ) ^ N) ∂normalizedVolume ι := by
      simp only [fockMoment_smul]
      grw [h_growth]
    _ = C * fockMoment N v := by
      rw [fockMoment, ← lintegral_const_mul C (by fun_prop)]
      simp only [mul_comm, mul_left_comm]

/-! ### Approximation by polynomial vectors -/

/-! ### The Weil representation -/

end New.Fock

/-!
## Bounds for functionals controlled by short differences

The hypothesis: ℓ is a bounded functional whose values are controlled by its differences under
Heisenberg translations `New.Fock.realHeisenbergOp` of size at most t.
-/

section MomentDifference

open _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Matrix _root_.Matrix

/-- For each `N` there is a constant `C ≥ 0` as follows. Let `t ≥ 0` and let `ℓ` be a bounded
functional on the Fock space. Suppose that, if `t < 1`, every real `B` that bounds
`‖ℓ f - ℓ (realHeisenbergOp y f)‖` for all `y` with `‖y‖ ≤ t` also bounds `‖ℓ f‖`, for every vector
`f`. Then `‖ℓ v‖` is at most `C ‖ℓ‖ tᴺ` times the `N`-th moment of `v`, for every vector `v`. -/
lemma New.Fock.exists_enorm_le_mul_fockMoment_of_norm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (N : ℕ) :
    ∃ C : NNReal, ∀ (t : ℝ) (ℓ : fockSpace ε →L[ℂ] ℂ) {v : fockSpace ε}, 0 ≤ t →
      (t < 1 → ∀ (f : fockSpace ε) (B : ℝ),
        (∀ y : ι → ℂ, ‖y‖ ≤ t → ‖ℓ f - ℓ (realHeisenbergOp y f)‖ ≤ B) → ‖ℓ f‖ ≤ B) →
      ‖ℓ v‖ₑ ≤ ENNReal.ofReal (C * ‖ℓ‖ * t ^ N) * fockMoment N v := by
  -- By superposition (`enorm_le_mul_fockMoment`) it is enough to bound `ℓ` on the translates of the
  -- vacuum. For `t ≥ 1` the norm of `ℓ` suffices.
  obtain ⟨C, hC, h_bound⟩ := exists_norm_realHeisenbergOp_polyVector_le (ε := ε) N 1
  refine ⟨⟨C, hC⟩ + ‖(vacVector : fockSpace ε)‖₊, fun t ℓ v ht h_diff ↦
    enorm_le_mul_fockMoment N fun z ↦ (div_le_iff₀ (by positivity)).2 ?_⟩
  rcases lt_or_ge t 1 with ht_lt | ht_ge
  · calc ‖ℓ (realHeisenbergOp z vacVector)‖
      _ ≤ C * ‖ℓ‖ * t ^ N * (1 + ‖z‖) ^ N := by
        simpa using h_bound t ℓ ht ht_lt.le (h_diff ht_lt) z
      _ ≤ (C + ‖(vacVector : fockSpace ε)‖) * ‖ℓ‖ * t ^ N * (1 + ‖z‖) ^ N := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg _)
  · calc ‖ℓ (realHeisenbergOp z vacVector)‖
      _ ≤ ‖(vacVector : fockSpace ε)‖ * ‖ℓ‖ * 1 * 1 := by
        grw [ℓ.le_opNorm, Heisenberg.Rep.norm_map, mul_one, mul_one, mul_comm]
      _ ≤ (C + ‖(vacVector : fockSpace ε)‖) * ‖ℓ‖ * t ^ N * (1 + ‖z‖) ^ N := by
        gcongr
        · exact le_add_of_nonneg_left hC
        · exact one_le_pow₀ ht_ge
        · exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))

end MomentDifference
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.FockSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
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

/-! ## Rapid sections with prescribed values -/

section RapidSections

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Function _root_.ContinuousLinearMap _root_.Real _root_.Complex _root_.Function.Complex _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.Matrix.Norms.Elementwise _root_.ContDiff _root_.GRHReadable.Continuous _root_.Continuous _root_.Real.Continuous _root_.ENNReal

variable {ι ι' : Type}
  [Fintype ι]
  [DecidableEq ι]
  [Fintype ι']
  [DecidableEq ι']
  {ε : ι → ℤˣ}
  {ε' : ι' → ℤˣ}
  {p : Type}
  [Fintype p]
  [DecidableEq p]

/-- The coherent state at `a`, the translate of the vacuum by `a`, takes at `w` the value of the
bicharacter at `(a, w)` times the vacuum at `w - a`, both exponentials. -/
lemma realHeisenbergOp_vacVector_apply {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {ε' : ι' → ℤˣ} (a w : ι' → ℂ) :
    (realHeisenbergOp a vacVector : fockSpace ε') w =
      cexp ((star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2) *
        cexp (-(star (w - a) ⬝ᵥ (w - a)) / 2) := by
  rw [heisenbergOp_apply]
  rfl

omit [DecidableEq ι] [DecidableEq p] in
/-- Let `A x` be a smooth family of real-linear maps from `ℂ ^ ι` to `ℂ ^ ι'`. The value at `w` of
the coherent state at `A x y` (the translate `realHeisenbergOp (A x y) vacVector` of the vacuum) is
`exp q`, with `q` smooth in `((y, w), x)` and homogeneous of degree two in `(y, w)`. -/
lemma exists_smooth_exponent_coherent {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) :
    ∃ q : ((ι → ℂ) × (ι' → ℂ)) × EuclideanSpace ℂ p → ℂ,
      (∀ (y : ι → ℂ) (w : ι' → ℂ) (x : EuclideanSpace ℂ p),
        cexp (q ((y, w), x)) = (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) ∧
      ContDiff ℝ ∞ q ∧
      ∀ r > (0 : ℝ), ∀ (t : (ι → ℂ) × (ι' → ℂ)) (x : EuclideanSpace ℂ p),
        q (r⁻¹ • t, x) / (r : ℂ)⁻¹ ^ 2 = q (t, x) := by
  -- `e a w` is the exponent of the bicharacter `β a w` plus that of the Gaussian at `w - a`.
  let e (a w : ι' → ℂ) : ℂ := (star w ⬝ᵥ signMatrix ε' *ᵥ a - star a ⬝ᵥ signMatrix ε' *ᵥ w) / 2 +
    -(star (w - a) ⬝ᵥ (w - a)) / 2
  refine ⟨fun ((y, w), x) ↦ e (A x y) w, fun y w x ↦ ?_, ?_, ?_⟩
  · show cexp (e (A x y) w) = realHeisenbergOp (A x y) vacVector w
    rw [realHeisenbergOp_vacVector_apply, ← Complex.exp_add]
  · simp only [e, dotProduct, Pi.star_apply, RCLike.star_def, mulVec, Pi.sub_apply, star_sub]
    fun_prop
  · intro r hr t x
    have hr_ne : (r : ℂ) ≠ 0 := mod_cast hr.ne'
    simp [e, mulVec_smul, star_trivial, field]

omit [DecidableEq ι] [DecidableEq p] in
/-- For `d` smooth of compact support and `A x` a smooth family of real-linear maps, the Fourier
transform in `x` of `d x` times the value at `w` of the coherent state
`realHeisenbergOp (A x y) vacVector` decays rapidly in `b` and `w`, with polynomial growth in `y`:
for all `M`, `n` its product with `(1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n` is at most
`C * (1 + ‖y‖) ^ (2 * M + n)`. -/
lemma exists_norm_fourier_coherent_le {d : EuclideanSpace ℂ p → ℂ} (d_smooth : ContDiff ℝ ∞ d)
    (d_supp : HasCompactSupport d) {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ}
    (hA : ContDiff ℝ ∞ A) (M n : ℕ) :
    ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ n *
          ‖FourierTransform.fourier
            (fun x : EuclideanSpace ℂ p ↦
              d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w)
            b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + n) := by
  obtain ⟨B, B_pos, hB⟩ := (d_supp.image hA.continuous).isBounded.exists_pos_norm_le
  -- The coherent state at `A x y` takes the value `exp (q ((y, w), x))` at `w`.
  obtain ⟨q, exp_q, q_smooth, q_homog⟩ := exists_smooth_exponent_coherent (ε' := ε') hA
  -- Non-stationary phase, for the functions `d x * exp (q (s, x) / a)`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ p) (s : (ι → ℂ) × (ι' → ℂ)) (a : ℂ) (D : ℝ),
      ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 → (∀ x ∈ tsupport d, ‖cexp (q (s, x) / a)‖ ≤ D) →
        (‖a‖ * (1 + ‖b‖)) ^ M *
          ‖FourierTransform.fourier (fun x ↦ d x * cexp (q (s, x) / a)) b‖ ≤ C * D :=
    exists_pow_mul_norm_fourier_le d_supp M (d_smooth.comp contDiff_snd) q_smooth
      fun _ _ ↦ image_eq_zero_of_notMem_tsupport
  set m : ℕ := 2 * M + n
  refine ⟨C * (rexp (m ^ 2) * (1 + B) ^ m), fun y w b ↦ ?_⟩
  simp only [← exp_q]
  set f : ℂ := FourierTransform.fourier (fun x ↦ d x * cexp (q ((y, w), x))) b
  let D : ℝ := rexp (m ^ 2) * (1 + B) ^ m * (1 + ‖y‖) ^ m
  set ρ : ℝ := 1 + ‖y‖ + ‖w‖ with hρ
  have ρ_pos : 0 < ρ := by positivity
  -- The Gaussian centred at `A x y` is at most `D / ρ ^ m` at `w`, as `‖A x‖ ≤ B`.
  have h_gauss (x : EuclideanSpace ℂ p) (hx : x ∈ tsupport d) :
      ‖cexp (q ((y, w), x))‖ ≤ D / ρ ^ m := by
    have h_rho_le : ρ ≤ (‖w - A x y‖ + 1) * ((1 + B) * (1 + ‖y‖)) := by
      unfold ρ
      grw [norm_le_norm_sub_add w (A x y), le_opNorm, hB _ ⟨x, hx, rfl⟩]
      nlinarith [norm_nonneg y, norm_nonneg (w - A x y), mul_nonneg B_pos.le (norm_nonneg y)]
    simpa [D, exp_q, le_div_iff₀, mul_comm _ (ρ ^ m), mul_assoc, ← mul_pow, ρ_pos,
      norm_eq_one] using
      pow_mul_realVac_le m h_rho_le ρ_pos.le (by positivity)
  -- Non-stationary phase at the rescaled point `ρ⁻¹ • (y, w)`, with parameter `a = ρ⁻¹ ^ 2`.
  have h_decay : (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ ≤ C * (D / ρ ^ m) := by
    -- `‖y‖, ‖w‖ ≤ ρ` and `1 ≤ ρ`, so the rescaled point and the parameter lie in the unit ball.
    have h_one_le : 1 ≤ ρ := by linarith [norm_nonneg y, norm_nonneg w, hρ]
    have h_point : ‖ρ⁻¹ • (y, w)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_of_nonneg ρ_pos.le, inv_mul_le_one₀ ρ_pos, Prod.norm_mk]
      exact max_le (by linarith [norm_nonneg w, hρ]) (by linarith [norm_nonneg y, hρ])
    have h_param : ‖(ρ : ℂ)⁻¹ ^ 2‖ ≤ 1 := by
      simpa [abs_of_pos ρ_pos] using inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) h_one_le)
    -- (`↓` applies the homogeneity of `q` before the default simp lemmas)
    simpa [f, ↓q_homog _ ρ_pos] using
      hC b (ρ⁻¹ • (y, w)) ((ρ : ℂ)⁻¹ ^ 2) (D / ρ ^ m) h_point h_param (by simp [ρ_pos.ne'])
        (by simpa only [q_homog _ ρ_pos] using h_gauss)
  -- The choice `m = 2 * M + n` makes the powers of `ρ` match.
  calc
    _ ≤ (1 + ‖b‖) ^ M * ρ ^ n * ‖f‖ := by
      gcongr
      simp [ρ]
    _ = (ρ⁻¹ ^ 2 * (1 + ‖b‖)) ^ M * ‖f‖ * ρ ^ m := by simp [m, field, pow_add, pow_mul, mul_pow]
    _ ≤ C * (D / ρ ^ m) * ρ ^ m := by gcongr
    _ = _ := by simp [D, field]

omit [DecidableEq p] in
/-- Finite moments of the superposition that `MixedModel.exists_isSchwartzVector_slice_eq`
integrates. Let `d` be smooth with compact support on `ℂ ^ p`, let `A x` be a smooth family of
real-linear maps from `ℂ ^ ι` to `ℂ ^ ι'`, let `ξ` be a Schwartz vector of the small Fock space and
`k` a continuous linear map. Put `G y x = d x • ξ y • realHeisenbergOp (A x y) vacVector` and let
`Ĝ y` be the Fourier transform of `G y` in `x`. Then for every `N` the integral over `(y, b)` of the
moment `fockMoment N (realHeisenbergOp (k b) (Ĝ y b))` is finite. -/
lemma lintegral_fockMoment_realHeisenbergOp_fourier_ne_top {d : EuclideanSpace ℂ p → ℂ}
    (d_smooth : ContDiff ℝ ∞ d) (d_supp : HasCompactSupport d)
    {A : EuclideanSpace ℂ p → (ι → ℂ) →L[ℝ] ι' → ℂ} (A_smooth : ContDiff ℝ ∞ A)
    {ξ : fockSpace ε} (hξ : IsSchwartzVector ξ) (k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ))
    (N : ℕ) :
    ∫⁻ z : (ι → ℂ) × EuclideanSpace ℂ p,
        fockMoment N (realHeisenbergOp (k z.2) (FourierTransform.fourier
          (fun x : EuclideanSpace ℂ p ↦
            d x • ξ z.1 • (realHeisenbergOp (A x z.1) vacVector : fockSpace ε')) z.2))
        ∂(normalizedVolume ι).prod volume ≠ ⊤ := by
  let G (y : ι → ℂ) (x : EuclideanSpace ℂ p) : fockSpace ε' :=
    d x • ξ y • realHeisenbergOp (A x y) vacVector
  have G_int (y : ι → ℂ) : Integrable (G y) :=
    integrable_of_hasCompactSupport (by fun_prop) d_supp.smul_right
  let Ĝ (y : ι → ℂ) : EuclideanSpace ℂ p → fockSpace ε' := FourierTransform.fourier (G y)
  -- The weights `(1 + ‖w‖) ^ (-r)` and `(1 + ‖b‖) ^ (-r')` are integrable.
  obtain ⟨r, int_w⟩ : (normalizedVolume ι').HasTemperateGrowth := inferInstance
  obtain ⟨r', int_b⟩ : (volume : Measure (EuclideanSpace ℂ p)).HasTemperateGrowth := inferInstance
  let M : ℕ := r' + ⌈‖k‖⌉₊ * N
  let m : ℕ := 2 * M + (r + N)
  -- Non-stationary phase bounds the Fourier transform of the values of the coherent states.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (y : ι → ℂ) (w : ι' → ℂ) (b : EuclideanSpace ℂ p),
      (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ (r + N) * ‖FourierTransform.fourier (fun x : EuclideanSpace ℂ p ↦
        d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) b‖ ≤
        C * (1 + ‖y‖) ^ (2 * M + (r + N)) :=
    exists_norm_fourier_coherent_le d_smooth d_supp A_smooth M (r + N)
  -- A pointwise bound for the integrand of `(1 + ‖k b‖) ^ N * fockMoment N (Ĝ y b)`, which bounds
  -- the `N`-th moment of `realHeisenbergOp (k b) (Ĝ y b)`.
  have h_point (y : ι → ℂ) (b : EuclideanSpace ℂ p) (w : ι' → ℂ) :
      (1 + ‖k b‖) ^ N * (1 + ‖w‖) ^ N * ‖Ĝ y b w‖ ≤
      |C| * (1 + ‖y‖) ^ m * ‖ξ y‖ * ((1 + ‖b‖) ^ r')⁻¹ * ((1 + ‖w‖) ^ r)⁻¹ := by
    let f : ℂ := FourierTransform.fourier
      (fun x ↦ d x * (realHeisenbergOp (A x y) vacVector : fockSpace ε') w) b
    have hf : Ĝ y b w = ξ y * f := by
      -- the value at `w` is a continuous linear functional, so it passes under the integral
      change valueAt w (FourierTransform.fourier (G y) b) = ξ y * f
      rw [fourier_eq, ← integral_comp_comm _ (by simp [G_int])]
      simp [f, G, fourier_eq, ← integral_const_mul, Circle.smul_def, mul_left_comm]
    -- `M` is chosen so that the powers of `1 + ‖b‖` match.
    calc
      _ ≤ ((1 + ‖b‖) ^ ⌈‖k‖⌉₊) ^ N * (1 + ‖w‖) ^ N * (‖ξ y‖ * ‖f‖) := by
        grw [hf, norm_mul, k.le_opNorm, Nat.le_ceil ‖k‖,
          one_add_le_pow_of_two_add_nonneg (by bound)]
      _ = (1 + ‖b‖) ^ M * (1 + ‖w‖) ^ (r + N) * ‖f‖ * ‖ξ y‖ * ((1 + ‖b‖) ^ r')⁻¹ *
          ((1 + ‖w‖) ^ r)⁻¹ := by
        simp [M, field, pow_add, pow_mul]
      _ ≤ _ := by grw [hC y w b, le_abs_self C]
  -- The right side of `h_point` (with `C`) is integrable in `((y, b), w)`, since `ξ` is a Schwartz
  -- vector and the weights are integrable; it dominates the integrand.
  have int_y : Integrable (fun y : ι → ℂ ↦ ((1 + ‖y‖ₑ) ^ m * ‖ξ y‖ₑ).toReal) (normalizedVolume ι) :=
    integrable_toReal_of_lintegral_ne_top (by fun_prop) (hξ m)
  have h_dom : Integrable (fun z : ((ι → ℂ) × EuclideanSpace ℂ p) × (ι' → ℂ) ↦
      C * ((1 + ‖z.1.1‖ₑ) ^ m * ‖ξ z.1.1‖ₑ).toReal * (1 + ‖z.1.2‖) ^ (-(r' : ℝ)) *
        (1 + ‖z.2‖) ^ (-(r : ℝ))) (((normalizedVolume ι).prod volume).prod (normalizedVolume ι')) :=
    ((int_y.const_mul C).mul_prod int_b).mul_prod int_w
  refine (h_dom.hasFiniteIntegral.trans_le' ?_).ne
  -- `fockMoment N (realHeisenbergOp y v) ≤ (1 + ‖y‖) ^ N * fockMoment N v`, then compare the
  -- integrands.
  grw [lintegral_prod _ h_dom.aestronglyMeasurable.enorm, fockMoment_realHeisenbergOp_le,
    (fockMoment_eq ..).le, lintegral_const_mul_le]
  gcongr with ⟨y, b⟩ w
  -- (`↓` moves the comparison to real numbers, where `h_point` lives, before the other lemmas)
  simpa (disch := finiteness) [↓← toReal_le_toReal, toReal_add, abs_of_pos, ← mul_assoc] using
    h_point y b w

/-- At `(x + x, -π i b)`, the bicharacter of the positive signature is the Fourier character: both
are `exp (π i ∑ₖ (xₖ b̄ₖ + x̄ₖ bₖ))`. -/
lemma realHeisenberg_β_eq_fourierChar (x : p → ℂ) (b : EuclideanSpace ℂ p) :
    ((realHeisenberg 1).β (x + x) ((-↑π * Complex.I) • b.ofLp) : ℂ) =
      (fourierChar (inner ℝ b (.toLp 2 x)) : ℂ) := by
  simp [realHeisenberg, PiLp.inner_apply, -neg_mul, dotProduct, mul_sum,
    ← sum_sub_distrib, -mul_re, re_eq_add_conj]
  simp only [Finset.sum_div]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)

end RapidSections

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

namespace New.TameLocalChar

open _root_.GRHReadable.New.SemilocalField

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

/-- A tame character χ has absolute value 1 at every unit t of O. -/
lemma norm_eq_one {t : F} (ht : IsIntegralUnit t) : ‖χ t‖ = 1 := by
  -- `(χ t)⁻¹` is the value of `h.resChar` at a unit of the finite residue ring, so a root of unity.
  have h_inv_eq : (χ t)⁻¹ = h.resChar (h.reduction ⟨t, ht.left⟩) := by
    rw [← h.isPrimitive_resChar_and_invOnUnits_eq.right, invOnUnits, ite_eq_left ht]
  have h_unit : IsUnit (h.reduction ⟨t, ht.left⟩) := .map _ (isIntegralUnit_iff_isUnit.1 ht)
  have h_ord : IsOfFinOrder (χ t)⁻¹ := by
    rw [h_inv_eq]
    exact h.resChar.toMonoidHom.isOfFinOrder h_unit.isOfFinOrder
  simpa using h_ord.norm_eq_one

end New.TameLocalChar

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype

attribute [local instance low] Fintype.ofFinite

/-- An integral invertible matrix over F cut into column blocks (K I L), with its integral inverse
cut into row blocks `dualK`, `dualI`, `dualL`; the blocks K and L have `p` columns, I has `n`. -/
structure IntegralFrame (F : Type*) [SemilocalField F] (m n p : Type) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] where
  /-- The first block of columns of the basis. -/
  K : Matrix m p F
  /-- The last block of columns of the basis. -/
  L : Matrix m p F
  /-- The middle block of columns of the basis. -/
  I : Matrix m n F
  /-- The block of rows of the dual basis that is dual to `K`. -/
  dualK : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `L`. -/
  dualL : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `I`. -/
  dualI : Matrix n m F
  /-- The matrix `P` with column blocks `K, I, L` and the matrix `Q` with row blocks
  `dualK, dualI, dualL` have entries in `O` and are inverse to each other. -/
  isIntMatrix_and_mul_eq_one :
      let P : Matrix m (p ⊕ n ⊕ p) F := fromCols K (fromCols I L)
      let Q : Matrix (p ⊕ n ⊕ p) m F := fromRows dualK (fromRows dualI dualL)
      IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Lengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sizes, lengths and balanced frames

A filtration `ofSize i` of the ring `A` measures numbers, vectors and matrices on one scale L. It
gives the length of a vector at a point `g` of the unitary group, the induced length on the quotient
Y^(l) along the frame, and balanced frame vectors.

Letters used in this folder: G^(l) = `floorGroup l`, R^(l) = `partialUnitriangularGroup l`,
U_(<l) = `unipotentBelow l`; Y^(l) is the quotient of the vectors orthogonal to the e_b, b < l, by
their span; for a place datum `F` (`New.Floors.PlaceData`), K = `F.boxSet` is its compact set and
M = `F.levelUnit` its modulus; for a gauge `Γ` (`New.Floors.Gauge`), Λ = `Γ.loss` is its constant.

## Guide to this folder

The files of this folder bound the local densities of pairs of frames, at a real place and over the
ring of all finite places of a finite set. Steps 3 to 6 rest on the gains of step 13, which steps 7
to 12 prepare.

1. Gauges, lengths of vectors and balanced frames. `New.Floors.Gauge`, `New.Floors.Size.LengthLeAt`,
   `New.Floors.Size.IsBalanced`.
2. A density is an integral over a position and two frames. `New.Floors.PlaceData.floorForm`,
   `New.Floors.Gauge.integral_psi_mul_floorForm_succ`,
   `New.Floors.Gauge.inner_besselOrbitalIntegral`.
3. The positions are cut into shells by their height; a few factors of the gain pay for the sum over
   the shells. `New.Floors.Gauge.IsShell`, `New.Floors.Gauge.lintegral_le_of_shells`.
4. The finite places, taken together: the decay in the frequency and the mass on the congruence
   subgroup. `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`,
   `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`.
5. The gain in the mass from the fixed vectors, and the resulting system.
   `New.Filling.IsFillingData.exists_intermediateGroup_places`,
   `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem`.
6. The mass at a real place, against the uncut Bessel function.
   `New.Floors.IsCutBessel.norm_floorForm_zero_le`.
7. Plancherel's formula on a quadric, for the pivots and for the vectors after them.
   `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`, `New.Floors.Gauge.lintegral_section_le`,
   `New.Floors.Gauge.parseval_heisenbergMeasure_le`.
8. Depth, and a subspace of large rank that looks the same from both points.
   `New.Floors.PlaceData.depth`, `New.Floors.PlaceData.depthWeight`,
   `New.Floors.PlaceData.commonVectors`.
9. Deep vectors are rare, and long coordinates force depth.
   `New.Floors.Gauge.floorMassLe_depth_pow`,
   `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`.
10. A position of large height has a deep vector after the head.
    `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
    `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`.
11. One frame, along the Heisenberg groups. `New.Floors.Gauge.lintegral_weightedSquareIntegral_le`.
12. A weight made of depths separates the two frames.
    `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
    `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`.
13. The gains at one position: a frequency, two heads, a deep vector.
    `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`,
    `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`,
    `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`.

The equation of a quadric is solved in a block of orthonormal coordinates, in the same way at both
kinds of place (`New.Floors.Place.IsSolvedIn`, `New.Floors.Gauge.exists_blockKernel`). Both pivots
are first moved into one space; their equations are solved in two disjoint blocks, and Plancherel's
formula acts on the orthonormal coordinates off both blocks.

## Main definitions and results

* `New.Floors.Size`, `New.Floors.Size.vecsOfSize`, `New.Floors.Size.HasMatrixSize`: sizes of
  numbers, vectors and matrices.
* `New.Floors.weylRatio`, `New.Floors.coe_weylRatio`: the quotient of two Weyl elements is diagonal.
* `New.Floors.IsOrthogonalBelow`, `New.Floors.CongrBelow`: the vectors of Y^(l) and their lifts.
* `New.Floors.Size.LengthLeAt`, `New.Floors.Size.InducedLengthLe`, `New.Floors.Size.IsBalanced`:
  lengths at a point, induced lengths, balanced vectors.
* `New.Floors.Size.GaugesDifferLe`, `New.Floors.Size.HasShortDual`, `New.Floors.Size.IsHead`: the
  notions compared in `New.Spanning.Frames.TwoGauges`.

Notions from other files:
* `New.Shape.BesselIndex`: the index set of the basis e_a, x_i, z, e*_a (a < ϱ) of V; the x_i and z
  form the middle block.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix `T`; `New.Floors.IsHermitianUnit` says that it is hermitian and invertible, and `T.G` is
  its unitary group.
* `New.BesselIndex.level`, `New.Floors.FloorGroups.floorOf`: e_a has level `a`, the middle block
  level `ϱ`, e*_a level `2ϱ - a`; both e_a and e*_a have floor `a`, z has floor `ϱ` and the x_i have
  floor `ϱ + 1`.
* `New.Shape.Form.partialUnitriangularGroup`: the group R^(l), for l ≤ ϱ + 1 unitriangular on the
  first l vectors of the frame (e_0, …, e_(ϱ-1), e_ϱ = z).
* `New.Shape.Form.unipotentBelow`: the group U_(<l) of the isometries that are unitriangular when
  the basis vectors of floor at least l are all given the middle level `ϱ`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section Size

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin

variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β : A}

/-!
## Sizes, lifts and lengths

The basis is indexed by `𝔰.BesselIndex`: `inl a` is e_a and `eStar a = inr (inr a)` is e*_a
(`a < ϱ`), in hyperbolic pairs.
-/

variable {T}
  {i j : ℕ}
  {s g x u : T.G}
  {v w : 𝔰.BesselIndex → A}
  {a : Fin 𝔰.ϱ}
  {p q : ℕ → Aˣ}
  {r : Aˣ}
  {X Z : Matrix l 𝔰.BesselIndex A}

/-- The quotient w_q⁻¹ w_p of two Weyl elements of the first j hyperbolic pairs. Here
w_p = `weylElem j p` sends e_a to p_a e*_a and e*_a to (star p_a)⁻¹ e_a for a < j. -/
noncomputable def weylRatio (j : ℕ) (p q : ℕ → Aˣ) : T.G := (weylElem j q)⁻¹ * (weylElem j p : T.G)

/-- The matrix of `weylRatio j p q` = w_q⁻¹ w_p is diagonal. For a < min j ϱ, its entry at e_a is
p_a / q_a and its entry at e*_a is `star` of q_a / p_a. Every other diagonal entry is 1. (Both e_a
and e*_a have floor a, and only e_a has level below ϱ.) -/
lemma coe_weylRatio :
    ((weylRatio j p q : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) =
      diagonal fun i : 𝔰.BesselIndex ↦
        if floorOf i < j ⊓ 𝔰.ϱ then
          if level i < 𝔰.ϱ then
            (p (floorOf i) / q (floorOf i)).val
          else
            star (q (floorOf i) / p (floorOf i)).val
        else
          1 := by
  -- Column by column: w_p exchanges e_a and e*_a up to a scalar, and w_q⁻¹ exchanges them back.
  ext i k
  obtain ⟨h_invol, h_floor, h_level⟩ : oppositeIndex (oppositeIndex k) = k ∧
      floorOf (oppositeIndex k) = floorOf k ∧ level (oppositeIndex k) + level k = 2 * 𝔰.ϱ :=
    oppositeIndex_involutive_and_floorOf_level k
  by_cases hk : floorOf k < j ∧ floorOf k < 𝔰.ϱ
  · have h_swap : level (oppositeIndex k) < 𝔰.ϱ ↔ ¬level k < 𝔰.ϱ := by
      grind [floorOf_level_cases k]
    obtain rfl | hik := eq_or_ne i k
    · by_cases hi : level i < 𝔰.ϱ
      · rw [diagonal_apply_eq, div_eq_inv_mul]
        simp [weylRatio, weylElem, weylOn, mul_apply, hk, h_invol, h_floor, h_swap, hi]
      · simp [weylRatio, weylElem, weylOn, mul_apply, hk, h_invol, h_floor, h_swap, hi,
          division_def]
    · simp [weylRatio, weylElem, weylOn, mul_apply, hk, h_invol, h_floor, hik]
  · obtain rfl | hik := eq_or_ne i k
    · simp [weylRatio, weylElem, weylOn, mul_apply, hk]
    · simp [weylRatio, weylElem, weylOn, mul_apply, hk, hik]

/-- The inverse of w_q⁻¹ w_p is w_p⁻¹ w_q. -/
lemma weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := by simp [weylRatio]

/-- For a < ϱ, the number of basis indices of floor at least a + 1 is k + 1 + 2(ϱ − (a + 1)), the
rank of the orthogonal complement of the first a + 1 hyperbolic planes. Here k + 1 is the rank of
the middle block. -/
lemma card_subtype_succ_le_floorOf_eq :
    Fintype.card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) := by
  -- Count the e_b with b > a, the middle block and the e*_b with b > a.
  have h_blocks : Fintype.card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} =
      (𝔰.ϱ - 1 - a) + (𝔰.k + 1 + (𝔰.ϱ - 1 - a)) := by
    simp [card_congr .subtypeSum, Fintype.card_subtype, filter_lt_eq_Ioi]
  lia

/-! ### Quotients along the frame

For `l ≤ ϱ` the space Y^(l) is the quotient of the vectors orthogonal to e_0, …, e_(l-1) by the span
of these vectors, so e_a lies in Y^(a). Its elements are handled through their lifts. -/

end Size

end New.Floors

end
end GRHReadable
end


