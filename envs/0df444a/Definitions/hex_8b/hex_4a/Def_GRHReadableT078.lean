-- Prove2me | Definitions.hex_8b.hex_4a.Def_GRHReadableT078
-- name    : GRHReadableT078
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:25:15.970658+00:00
-- url     : https://prove2.me/theorems/8b4a30da-2483-5db9-b5d2-5a16c0f9087e
-- title:
--   Definitions bundle GRHReadableT078 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 135 declarations of that development: 10 definitions, 1 inductive type or structure, 3 instances and 121 theorems. The definitions and types are `GRHReadable.New.CMTypeOver`, `GRHReadable.New.Cohomology.IsRealTimesNorm`, `GRHReadable.New.Cohomology.quadraticIdeleChar`, `GRHReadable.New.Filling.sublatticeBasis`, `GRHReadable.New.GL.comulMatrix`, `GRHReadable.New.HeckeCommute`, `GRHReadable.New.Parameters.vacuumRoot`, `GRHReadable.New.Parameters.α`, `GRHReadable.New.diagonalAtPlaces`, `GRHReadable.New.normPairClosure`, `GRHReadable.New.placesAbove`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Landherr`, `Lib.CM.ChowlaSelberg`, `Lib.CM.FormalGroup.IntegralParameter`, `Lib.CM.Integrality.IntegralSections`, `Lib.CM.Integrality.IsogenyIntegrality`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.Global.CMSplittingCharacters`, `Lib.ClassField.Global.NormTheorems`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GaloisRep.BaseChange.CommutingHeckeFamilies`, `Lib.GaloisRep.KillingPolynomials`, `Lib.General.Algebra.SeriesBounds`, `Lib.General.LinearAlgebra.MatrixNormBounds`, `Lib.General.NumberTheory.PadicLimitsValuation`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.MixedModel.NamedData`, `Lib.Weil.MixedModel.RealTheta`, `Lib.Weil.MixedModel.SchwartzBruhat`, `New.Derivatives.Field.WeilData`, `New.Spanning.RemainingTerms.SiegelLemma`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063` and `GRHReadableT064` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT094`, `GRHReadableT095`, `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100` and `GRHReadableT101`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_a3.hex_b9.Def_GRHReadableT064

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Artin's reciprocity law and the sign law

Global reciprocity for a number field `K` with absolute Galois group `Γ`, on finite ideles.

## Overview of this theory

Class field theory, local duality and Hecke `L`-functions, in the cases that the proof uses. Here
`K` is a number field and `Γ` an absolute Galois group.

* `New.IsHeckeOfType.eulerProd_ne_zero`: for a Hecke character `ψ` of `K` whose infinity type is
  given by an integer at each infinite place, with `ψ ^ 2 ≠ 1`, and a finite set `S` of primes, the
  partial `L`-function `L^S(s, ψ)` is nonzero for real `s ≥ 1`.
* `New.IsLocalGalois.classOfInvariant_bijective`: for a henselian local field `k` of characteristic
  `0`, not necessarily complete, the map from `ℚ/ℤ` to `H²(Γ, k̄ˣ)` is bijective. So the Brauer
  group of `k` is `ℚ/ℤ`.
* `New.exists_comp_artinMap`: for totally complex `K`, a continuous homomorphism from the finite
  ideles `𝔸_fˣ` to a `T₁` group that is trivial on `Kˣ` factors continuously through `Art`.
* `New.card_mul_card_le_of_orthogonal`: let `k` be local with valuation ring `O`, `l` a prime with
  `#(O/l) = l ^ d`, and `M` a finite Galois module killed by `l ^ r`. Suppose `M` is fixed by a
  subgroup `Q` containing an `l`-power of every element. If groups of 1-cocycles `X` in
  `Hom(M, k̄ˣ)` and `W` in `M` are orthogonal under cup product, then `#X · #W ≤ #M ^ (2 + d)`.
* `New.RelationSetting.exists_card_cocycles_le`: let `K` be totally complex and `M` finite, killed
  by `ℓ ^ r`, unramified outside a finite set `S`, with local conditions at `S` that contain the
  coboundaries. Relations are equivariant homomorphisms from an open normal subgroup `U` to the dual
  of `M` that obey the reciprocity law at the primes split for `U`. If some element is central
  modulo `U`, fixes the roots of unity of `ℓ`-power order and fixes no nonzero vector, the number of
  relations is bounded from below by the number of Selmer cocycles and the local terms.

These replace local and global class field theory (finite ideles only, no Weil group), local Tate
duality and the Greenberg–Wiles formula (inequalities for cocycles; no perfect pairing, no dual
Selmer group), and the continuation of Hecke `L`-functions (infinity type given by integers, real
`s` only).

`Places` and `GaloisCohomology` give the setting. `Local` builds the invariant and the local Artin
map, and `LocalDuality` counts by Kummer theory and dévissage. In `Global`, prime densities from
`HeckeL` give the second inequality. This gives Chebotarev and, with Tate's index formula for
`S`-units, Albert–Brauer–Hasse–Noether. Norm and existence theorems come next. `GreenbergWiles`
counts cocycles by `S`-units and power residue reciprocity. `Grunwald`, `Avatar` and
`HeckeCharacter` hold applications. `New.exists_avatar` is in `Lib.PadicHodge.Characters`.

## This file

* `New.artin_reciprocity`: if the symbol `(ξ, x)` dies on an open subgroup containing the complex
  conjugations, the character `ξ` kills the Artin symbol of `x ∈ Kˣ`. This applies when `ξ` kills
  the conjugations (`New.abelianLift_artinMap_principalIdele_eq_one`) or `x` is totally positive
  (`New.artinMap_principalIdele_eq_one_of_isTotallyPositive`).
* `New.abelianLift_artinMap_principalIdele_eq_one_iff`: the sign law for characters nontrivial on
  all conjugations.

The case `K(μ_q)` is `New.artin_reciprocity_cyclotomic`. Characters `χ : New.QZChar Γ` are
continuous with values in `ℚ/ℤ`. `New.QZChar.abelianLift χ` is the induced map on the
abelianisation, written multiplicatively. `artinMap Γ (principalIdele x)` is the Artin symbol of the
finite idele of `x`. Only `Γ` is an explicit argument of `artinMap`; `ideleAt v` takes the component
at `v` of an idele. There are no components at the real places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K (Ω the fixed algebraic
  closure of ℚ; `EmbeddedNumberField K` puts the number field `K` inside Ω) as its Galois group,
  with open stabilisers.
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(Γ, M) of a character χ : Γ → ℚ/ℤ and an
  invariant w; here M = Ωˣ (`New.unitsModule`), and `DiscreteUnits.ofBase` sends `x ∈ Kˣ` to an
  invariant of Ωˣ, and `resH2` restricts classes to a subgroup.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab, through the decomposition group of the chosen
  valuation subring `New.placeOver v` over v.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Algebra _root_.IsCyclotomicExtension _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.NumberField.HeightOneSpectrum _root_.Polynomial _root_.GRHReadable.Valuation _root_.Valuation _root_.IsAlgClosed _root_.ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### The law in general -/

/-- Sign law: let `χ` be a character of `Γ` that is nonzero on every complex conjugation. Then for
`b ∈ Kˣ`, `χ` kills the Artin symbol of `b` exactly when the norm of `b` to `ℚ` is positive.

This is a consequence of the global Artin reciprocity law; it describes `χ ∘ artinMap` only on
principal finite ideles and only for characters nonzero on every complex conjugation. -/
lemma abelianLift_artinMap_principalIdele_eq_one_iff {χ : ↥(QZChar Γ)}
    (h : ∀ c : Γ, IsComplexConj c → χ.val c ≠ 0) (b : Kˣ) :
    abelianLift χ (artinMap Γ (principalIdele b)) = 1 ↔ 0 < Algebra.norm ℚ b.val := by
  -- `χ` and the character `ξ` of the cube roots of unity agree on complex conjugations, so the law
  -- applies to `χ - ξ`.
  obtain ⟨ξ, h_ker, h_sign⟩ := artin_reciprocity_cyclotomic (Γ := Γ) (K := K) (q := 3) ⟨by simp⟩
  have h_diff (c : Γ) (hc : IsComplexConj c) : (χ - ξ).val c = 0 := by
    -- As `c² = 1`, a nonzero value at `c` is the element of order 2.
    have h_half (ψ : QZChar Γ) (hψ : ψ.val c ≠ 0) : ψ.val c = ofZMod 2 1 := by
      have h_two : 2 • ψ.val c = 0 := (two_nsmul _).trans (map_mul_eq_one (toHom ψ) hc.mul_self)
      rcases Fin.exists_fin_two.mp (exists_ofZMod h_two) with h_zero | h_one
      · exact absurd (h_zero.symm.trans (map_zero _)) hψ
      · exact h_one.symm
    -- `c` raises the cube roots of unity to the power `-1 ≠ 1`.
    have hξ : ξ.val c ≠ 0 := fun h0 ↦
      absurd (hc.cyclotomicCharMod_eq_neg_one.symm.trans (h_ker.le h0)) (by decide)
    simp [h_half χ (h c hc), h_half ξ hξ]
  rw [← sub_add_cancel χ ξ, abelianLift_add_eq_mul]
  simp [abelianLift_artinMap_principalIdele_eq_one (χ - ξ) b h_diff, h_sign]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.NormTheorems
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Surjectivity of the Artin map, Hasse's norm theorem and norm groups of cyclic extensions

Global class field theory for cyclic extensions of a number field `K`, deduced from the reciprocity
law, the second inequality `New.second_inequality` and `New.albert_brauer_hasse_noether`.

* `New.artinMap_surjective`: the Artin map from the finite ideles onto `Γ^ab` is surjective.
* `New.exists_isProGalois_ker_of_isCyclic`: a cyclic extension `L/K` is cut out by a character.
* `New.hasse_norm`: Hasse's norm theorem, for totally positive elements.
* `New.index_ker_abelianLift_comp_artinMap`, `New.abelianLift_artinMap_eq_one_iff`: if `χ` cuts out
  `L`, the kernel of `χ ∘ artinMap` has index `[L : K]` and consists of totally positive elements of
  `Kˣ` times norms from `L`.

Notions from other files:
* `New.Ω` is an algebraic closure of `ℚ`, and `New.EmbeddedNumberField K` is a number field `K`
  with an embedding in `Ω`. `New.IsProGalois Γ K Ω` says that `Γ` is the profinite Galois group of
  `Ω/K`.
* `New.artinMap Γ` is the global Artin map from the finite ideles `(𝔸f K)ˣ` of `K` to the
  topological abelianisation `Γ^ab` of `Γ`, chosen so that a character takes at `artinMap Γ a` the
  product of its values at the local Artin symbols of the components of `a`.
* A `χ : New.QZChar Γ` is a continuous character `Γ → ℚ/ℤ`; `New.QZChar.toHom χ` and
  `New.QZChar.abelianLift χ` are its multiplicative forms on `Γ` and `Γ^ab`. "`χ` cuts out `L`" is
  the instance `IsProGalois (ker χ) L Ω`, with `New.QZChar.ker`.
* `New.IsTotallyPositive x`: every ring homomorphism `K → ℝ` sends `x` to a positive number.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.QuotientGroup _root_.GRHReadable.Set _root_.Set _root_.Module _root_.GRHReadable.Function _root_.Function _root_.IsScalarTower _root_.Algebra _root_.IsScalarTower.Algebra

variable (Γ : Type)
  {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (χ : QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

variable {Γ} [IsScalarTower K L Ω] [hχ : IsProGalois (ker χ) L Ω] [IsGalois K L]

omit [EmbeddedNumberField K] [EmbeddedNumberField L] in
variable [NumberField K] [NumberField L] in
/-- Hasse's norm theorem. Let `L / K` be a cyclic extension of number fields. A totally positive `x`
in `K` that is a local norm (a limit of norms from `L` in the completion `LocField v` of `K` at `v`)
at every finite place `v` is a norm.

A case of the Hasse norm theorem, with x assumed totally positive, which is stronger than being a
local norm at each real place. -/
lemma hasse_norm [IsCyclic Gal(L/K)] (x : Kˣ)
    (h_loc : ∀ v : FinPlace K,
      algebraMap K (LocField v) x ∈ closure
        (range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y)))
    (hx_pos : IsTotallyPositive x.val) :
    ∃ z : Lˣ, z.map (Algebra.norm K) = x := by
  -- Embed `L` in `Ω` and let `χ` cut it out. Then `x` is a norm exactly when the symbol `(χ, x)`
  -- vanishes in the Brauer group, which by Albert–Brauer–Hasse–Noether
  -- (`albert_brauer_hasse_noether`) can be checked place by place; total positivity takes care of
  -- the real places.
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨χ, hχ⟩ := exists_isProGalois_ker_of_isCyclic (K := K) (L := L) inferInstance
  -- `α` is the symbol `(χ, x)` in the Brauer group.
  set α : (unitsModule Gal(Ω/K)).H2 :=
    cyclicClass (unitsModule Gal(Ω/K)).ρ χ (DiscreteUnits.ofBase Gal(Ω/K) Ω (Additive.ofMul x))
  obtain ⟨U, hU_conj, hU_res⟩ : ∃ U : OpenSubgroup Gal(Ω/K),
      (∀ c : Gal(Ω/K), IsComplexConj c → c ∈ U) ∧ (unitsModule Gal(Ω/K)).resH2 U α = 0 :=
    hx_pos.exists_resH2_cyclicClass_eq_zero (χ := χ)
  -- At a finite place `v` the symbol vanishes since `x` is a limit of norms in `K_v`.
  have h_dec {A : ClosurePlace} {v : FinPlace K} (hv : IsPlaceOver A v) :
      (unitsModule Gal(Ω/K)).resH2 (decompGroup Gal(Ω/K) A) α = 0 :=
    hv.abelianLift_artinAt_eq_one_iff.mp (abelianLift_artinAt_eq_one_of_mem_closure (h_loc v))
  have hα_zero : α = 0 := albert_brauer_hasse_noether α h_dec U hU_conj hU_res
  exact (cyclicClass_eq_zero_iff_norm (J := hχ) x).mp hα_zero

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.FinPlace end GRHReadable.New.FinPlace
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.SplittingChar end GRHReadable.New.SplittingChar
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

namespace New.Cohomology

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.QZChar _root_.NumberField.IsCMField _root_.NumberField.IsTotallyReal _root_.GRHReadable.New.SplittingChar _root_.Units _root_.NumberField.Units _root_.NumberField.IsCMField.Units _root_.Algebra _root_.GRHReadable.New.FinPlace _root_.GRHReadable.Function _root_.Function

section CMField

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The norm to `L⁺` of a finite adele `y` of `L`, seen in the adeles of `L`, is `y ȳ`. -/
lemma finAdeleIncl_adeleNorm_eq_mul_star (y : 𝔸f L) :
    finAdeleIncl (maximalRealSubfield L) L (adeleNorm (maximalRealSubfield L) L y) =
      y * star y := by
  -- Both sides are continuous in `y` and agree on the dense subring `L`.
  have h_on_L (a : L) :
      finAdeleIncl (maximalRealSubfield L) L (adeleNorm (maximalRealSubfield L) L (a : 𝔸f L)) =
        (a : 𝔸f L) * star (a : 𝔸f L) := by
    simp [norm_maximalRealSubfield_eq_mul_star, Subfield.algebraMap_ofSubfield]
  exact denseRange_algebraMap_finAdele.eq
    (f := fun y ↦ finAdeleIncl (maximalRealSubfield L) L (adeleNorm (maximalRealSubfield L) L y))
    (g := fun y ↦ y * star y) h_on_L (x := y)

/-- A property of the identity and of complex conjugation holds on all of `Gal(L/L⁺)`, which has
these two elements only. -/
lemma gal_maximalReal_induction {P : Gal(L/maximalRealSubfield L) → Prop} (h_one : P 1)
    (h_conj : P (complexConj L)) (σ : Gal(L/maximalRealSubfield L)) : P σ := by
  classical
  have h_cases : σ = 1 ∨ σ = complexConj L := by
    simpa [← pair_complexConj_eq_univ] using mem_univ σ
  rcases h_cases with rfl | rfl
  · exact h_one
  · exact h_conj

/-- Base change of finite ideles from `L⁺` to `L` sends `x` times the norm of `z` to `x z z̄`. -/
lemma map_finAdeleIncl_principalIdele_mul_adeleNorm (x : (maximalRealSubfield L)ˣ) (z : (𝔸f L)ˣ) :
    Units.map (finAdeleIncl (maximalRealSubfield L) L).toMonoidHom
        (principalIdele x * z.map (adeleNorm (maximalRealSubfield L) L)) =
      principalIdele (x.map (maximalRealSubfield L).subtype) * (z * star z) := by
  ext1
  simp [finAdeleIncl_adeleNorm_eq_mul_star, Subfield.algebraMap_ofSubfield]

/-- Galois descent: a finite idele `t` of `L` with `t̄ = t` comes from a finite idele of `L⁺`. -/
lemma exists_map_finAdeleIncl_eq_of_star_eq {t : (𝔸f L)ˣ} (ht : star t.val = t.val) :
    ∃ b : (𝔸f (maximalRealSubfield L))ˣ,
      Units.map (finAdeleIncl (maximalRealSubfield L) L).toMonoidHom b = t := by
  have h_one : ((1 : Gal(L/maximalRealSubfield L)) : L →+* L) = RingHom.id L :=
    RingHom.ext fun _ ↦ rfl
  have h_conj : (complexConj L : L →+* L) = starRingEnd L := RingHom.ext fun _ ↦ rfl
  have h_fixed (σ : Gal(L/maximalRealSubfield L)) : adeleMap (σ : L →+* L) t.val = t.val := by
    induction σ using gal_maximalReal_induction
    · rw [h_one, adeleMap_id]
    · rw [h_conj, ← star_eq_adeleMap, ht]
  -- the inverse of `t` is fixed by the Galois group too, so both come from adeles of `L⁺`
  have h_fixed_inv (σ : Gal(L/maximalRealSubfield L)) :
      adeleMap (σ : L →+* L) t⁻¹.val = t⁻¹.val := by
    apply t.mul_right_inj.mp
    rw [t.mul_inv, ← h_fixed σ, ← map_mul, t.mul_inv, map_one]
  obtain ⟨b, hb⟩ := mem_range_finAdeleIncl_iff.mpr h_fixed
  obtain ⟨c, hc⟩ := mem_range_finAdeleIncl_iff.mpr h_fixed_inv
  have hbc : b * c = 1 := adeleMap_injective (algebraMap (maximalRealSubfield L) L)
    (by rw [map_mul, hb, hc, t.mul_inv, map_one])
  exact ⟨mkOfMulEqOne b c hbc, ext hb⟩

/-- For an embedding of `L` in `Ω`, some character `χ` of `Gal(Ω/L⁺)` cuts out `L`: its kernel is
`Gal(Ω/L)`. -/
lemma exists_char_isProGalois_ker [Algebra L Ω] :
    ∃ χ : QZChar Gal(Ω/maximalRealSubfield L), IsProGalois (ker χ) L Ω :=
  exists_isProGalois_ker_of_isCyclic (isQuadraticExtension L).isCyclic

/-- Let `χ` cut out `L` over `L⁺`, and let `w = w̄` be a finite place of `L`. Then `χ` does not kill
all local Artin symbols at the place of `L⁺` below `w`, as this place does not split in `L`. -/
lemma exists_abelianLift_artinAt_ne_one [Algebra L Ω] {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] {w : FinPlace L} (hw : star w = w) :
    ∃ x : (LocField (w.below (maximalRealSubfield L)))ˣ,
      abelianLift χ (artinAt Gal(Ω/maximalRealSubfield L) (w.below (maximalRealSubfield L)) x) ≠
        1 := by
  let K : Subfield L := maximalRealSubfield L
  by_contra! h_local
  have h_place : IsPlaceOver (placeOver (w.below K)) (w.below K) :=
    (w.below K).isPlaceOver_placeOver
  have h_dec : decompGroup Gal(Ω/K) (placeOver (w.below K)) ≤ ker χ :=
    (h_place.artinAt_trivial_iff_decompGroup_le χ).mp h_local
  -- then `w.below K` splits in `L`, and no nontrivial element of `Gal(L/K)` fixes `w`
  obtain ⟨-, h_no_fix : ∀ σ : Gal(L/K), σ ≠ 1 → w.comap (σ : L →+* L) ≠ w⟩ :=
    h_place.q_eq_and_comap_ne_self_of_decompGroup_le h_dec w rfl
  exact h_no_fix (complexConj L) (complexConj_ne_one L) hw

end CMField

section CMTypeField

variable {L : Type} [Field L] [CMType L]

/-- Restricted to `L⁺`, the embeddings of the CM type are all the complex embeddings of `L⁺`,
each once. -/
lemma bijective_cmType_restrict :
    Bijective fun w : InfinitePlace L ↦ (Φ w).comp (maximalRealSubfield L).subtype := by
  -- Followed by `mk`, this is the bijection from the infinite places of `L` to those of `L⁺`; and
  -- `mk` is injective on the embeddings of `L⁺`, which are all real.
  have h_inj : Injective fun φ : maximalRealSubfield L →+* ℂ ↦ mk φ :=
    LeftInverse.injective fun φ ↦ embedding_mk_eq_of_isReal (complexEmbedding_isReal φ)
  have h_comp : (fun φ : maximalRealSubfield L →+* ℂ ↦ mk φ) ∘
      (fun w : InfinitePlace L ↦ (Φ w).comp (maximalRealSubfield L).subtype) =
        ⇑(equivInfinitePlace L) := by
    funext w
    rw [Function.comp_apply, ← comap_mk, mk_Φ]
    rfl
  refine .of_comp_left ?_ h_inj
  rw [h_comp]
  exact (equivInfinitePlace L).bijective

/-- For any signs `r w = ±1` at the infinite places `w` of `L`, there is a nonzero `a ∈ L⁺` such
that `r (mk φ) * φ a` is a positive real number for every complex embedding `φ` of `L` (weak
approximation for the signs of `L⁺`). -/
lemma exists_maximalRealSubfield_sign_eq (r : InfinitePlace L → ℤˣ) :
    ∃ a : (maximalRealSubfield L)ˣ, ∀ φ : L →+* ℂ, 0 < r (InfinitePlace.mk φ) * φ a.val := by
  -- Take the trace of a `y ∈ L` whose real parts have these signs.
  obtain ⟨y, hy⟩ : ∃ y : L, ∀ w : InfinitePlace L, 0 < r w * (Φ w y).re := by
    let V : Set (InfinitePlace L → ℂ) := Set.univ.pi fun w ↦ {c : ℂ | 0 < r w * c.re}
    have h_open : IsOpen V := isOpen_set_pi Set.finite_univ fun w _ ↦
      isOpen_lt continuous_zero (continuous_re.const_mul (r w))
    have h_mem : (fun w ↦ (r w : ℂ)) ∈ V := by simp [V]
    obtain ⟨y, hy⟩ : ∃ y : L, RingHom.pi Φ y ∈ V := denseRange_Φ.exists_mem_open h_open ⟨_, h_mem⟩
    exact ⟨y, fun w ↦ hy w (Set.mem_univ w)⟩
  have h_sign (φ : L →+* ℂ) :
      0 < r (InfinitePlace.mk φ) * φ (trace (maximalRealSubfield L) L y) := by
    -- `φ` is `Φ (mk φ)` or its conjugate, and the trace is `y + ȳ`
    have h_re : (φ y).re = (Φ (InfinitePlace.mk φ) y).re := by
      rcases Φ_mk_eq_or_star_eq φ with h_eq | h_eq <;> simp [← RingHom.congr_fun h_eq y]
    have h_pos : 0 < r (InfinitePlace.mk φ) * (φ y).re := by
      simpa [h_re] using hy (InfinitePlace.mk φ)
    simpa [trace_maximalRealSubfield_eq_add_star, lt_def, field] using h_pos
  have h_trace_ne : trace (maximalRealSubfield L) L y ≠ 0 := fun h_zero ↦ by
    simp [h_zero] at h_sign
  exact ⟨.mk0 _ h_trace_ne, h_sign⟩

section Character

variable [Algebra L Ω]

/-- The sign law for a CM field `L` with an embedding into `Ω`, the algebraic closure of `ℚ`. If
the character `χ` of `Gal(Ω/L⁺)` cuts out `L`, then it kills the Artin symbol of `b ∈ (L⁺)ˣ`
exactly when `∏ w, Φ w b` is positive. -/
lemma abelianLift_artinMap_eq_one_iff_prod_pos {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] (b : (maximalRealSubfield L)ˣ) :
    abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) (principalIdele b)) = 1 ↔
      0 < ∏ w : InfinitePlace L, Φ w (b.val : L) := by
  -- `χ` kills no complex conjugation, as `L` is totally complex, so it kills the symbol of `b`
  -- iff the norm of `b` to `ℚ` is positive (`abelianLift_artinMap_principalIdele_eq_one_iff`)
  have hχ_conj (c : Gal(Ω/maximalRealSubfield L)) (hc : IsComplexConj c) : χ.val c ≠ 0 :=
    fun h_zero ↦ hc.false_of_isTotallyComplex (c := (⟨c, h_zero⟩ : ker χ))
  -- `w ↦ Φ w` runs through the embeddings of `L⁺`, so the product is the norm of `b`
  have h_prod : ∏ w : InfinitePlace L, Φ w (b.val : L) =
      ∏ φ : maximalRealSubfield L →ₐ[ℚ] ℂ, φ b.val :=
    ((RingHom.equivRatAlgHom (maximalRealSubfield L) ℂ).bijective.comp
      bijective_cmType_restrict).prod_comp fun φ ↦ φ b.val
  simp [h_prod, abelianLift_artinMap_principalIdele_eq_one_iff hχ_conj, lt_def,
    ← norm_eq_prod_embeddings]

/-- Let `L` be a CM field with an embedding into `Ω`, the algebraic closure of `ℚ`, and `χ` a
character of `Gal(Ω/L⁺)` that cuts out `L`. Let `b` be a finite idele of `L⁺`, and let `s w = ±1`
be signs whose product is `1` exactly when `χ` kills the Artin symbol of `b`. Then `b` is `x` times
a norm from `L`, where `x ∈ (L⁺)ˣ` has the signs `s`. -/
lemma exists_sign_eq_principalIdele_mul_adeleNorm {χ : QZChar Gal(Ω/maximalRealSubfield L)}
    [IsProGalois (ker χ) L Ω] {b : (𝔸f (maximalRealSubfield L))ˣ} {s : InfinitePlace L → ℤˣ}
    (hs : abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) b) = 1 ↔
      ∏ w : InfinitePlace L, s w = 1) :
    ∃ (x : (maximalRealSubfield L)ˣ) (y : (𝔸f L)ˣ),
      (∀ φ : L →+* ℂ, 0 < s (mk φ) * φ x.val) ∧
        b = principalIdele x * y.map (adeleNorm (maximalRealSubfield L) L) := by
  -- The kernel of `f = χ ∘ artinMap` has index two and consists of the totally positive elements
  -- times norms.
  let K : Subfield L := maximalRealSubfield L
  let f : (𝔸f K)ˣ →* Multiplicative QZ := (abelianLift χ).comp (artinMap Gal(Ω/K))
  have h_index : f.ker.index = 2 :=
    (index_ker_abelianLift_comp_artinMap χ).trans (isQuadraticExtension L).finrank_eq_two
  obtain ⟨a, ha_sign⟩ := exists_maximalRealSubfield_sign_eq s
  -- by the sign law `f a = 1 ↔ f b = 1`, so `b / a` lies in `f.ker`
  have h_prod : 0 < (∏ w, s w : ℤˣ) * ∏ w : InfinitePlace L, Φ w (a.val : L) := by
    simpa [mk_Φ, prod_mul_distrib] using univ.prod_pos fun w _ ↦ ha_sign (Φ w)
  have h_sign_iff : ∏ w, s w = 1 ↔ 0 < ∏ w : InfinitePlace L, Φ w (a.val : L) := by
    rcases Int.units_eq_one_or (∏ w, s w) with h_one | h_neg
    · simpa [h_one] using h_prod
    · have h_prod_neg : ∏ w : InfinitePlace L, Φ w (a.val : L) < 0 := by simpa [h_neg] using h_prod
      simpa [h_neg] using lt_asymm h_prod_neg
  have h_mem_ker : b * principalIdele a⁻¹ ∈ f.ker := by
    rw [f.ker.mul_mem_iff_of_index_two h_index, map_inv, inv_mem_iff]
    exact (hs.trans h_sign_iff).trans (abelianLift_artinMap_eq_one_iff_prod_pos a).symm
  obtain ⟨x, z, hx_pos, hxz⟩ := (abelianLift_artinMap_eq_one_iff χ _).mp h_mem_ker
  refine ⟨a * x, z, fun φ ↦ ?_, by simp [mul_assoc, ← hxz]⟩
  -- `x` is totally positive, so `a * x` has the signs of `a`
  have hφx_pos : 0 < φ (x.val : L) := by
    simpa using zero_lt_real.mpr (hx_pos (complexEmbedding_isReal (φ.comp K.subtype)).embedding)
  simpa [mul_assoc] using mul_pos (ha_sign φ) hφx_pos

end Character

/-- Every finite idele of `L⁺` is an element of `(L⁺)ˣ` times a norm from `L`. -/
lemma exists_eq_principalIdele_mul_adeleNorm (b : (𝔸f (maximalRealSubfield L))ˣ) :
    ∃ (x : (maximalRealSubfield L)ˣ) (y : (𝔸f L)ˣ),
      b = principalIdele x * y.map (adeleNorm (maximalRealSubfield L) L) := by
  algebraize [Ω.fieldEmb L]
  obtain ⟨χ, hχ⟩ := exists_char_isProGalois_ker (L := L)
  -- take signs of product `1` if `χ` kills the symbol of `b`, and of product `-1` otherwise
  obtain ⟨s, hs⟩ : ∃ s : InfinitePlace L → ℤˣ,
      abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) b) = 1 ↔ ∏ w, s w = 1 := by
    by_cases hb : abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) b) = 1
    · exact ⟨1, by simp [hb]⟩
    · exact ⟨Pi.mulSingle Classical.ofNonempty (-1), by simp [hb]⟩
  obtain ⟨x, y, -, hxy⟩ := exists_sign_eq_principalIdele_mul_adeleNorm hs
  exact ⟨x, y, hxy⟩

/-- A finite idele `t` of `L` with `t̄ = t` is `x z z̄` with `x ∈ Lˣ` and `z` a finite idele. -/
lemma exists_eq_principalIdele_mul_mul_star_of_star_eq {t : (𝔸f L)ˣ} (ht : star t.val = t.val) :
    ∃ (x : Lˣ) (z : (𝔸f L)ˣ), t = principalIdele x * (z * star z) := by
  -- `t` is the base change of a finite idele `b` of `L⁺`, and `b` is `x` times a norm
  obtain ⟨b, hb⟩ := exists_map_finAdeleIncl_eq_of_star_eq ht
  obtain ⟨x, y, hxy⟩ := exists_eq_principalIdele_mul_adeleNorm b
  refine ⟨x.map (maximalRealSubfield L).subtype, y, ?_⟩
  rw [← hb, hxy, map_finAdeleIncl_principalIdele_mul_adeleNorm]

/-- Given signs `s w = ±1` of product `1`, there are `x ∈ Lˣ` and a finite idele `z` with
`x z z̄ = 1` such that every `φ x` is real with the sign that `s` gives to the place of `φ`. -/
lemma exists_sign_principalIdele_mul_norm_eq_one {s : InfinitePlace L → ℤˣ}
    (hs : ∏ w : InfinitePlace L, s w = 1) :
    ∃ (x : Lˣ) (z : (𝔸f L)ˣ),
      (∀ φ : L →+* ℂ, 0 < s (mk φ) * φ x.val) ∧ principalIdele x * (z * star z) = 1 := by
  algebraize [Ω.fieldEmb L]
  obtain ⟨χ, hχ⟩ := exists_char_isProGalois_ker (L := L)
  -- `χ` kills the Artin symbol of the idele `1` of `L⁺`
  have hs_one : abelianLift χ (artinMap Gal(Ω/maximalRealSubfield L) 1) = 1 ↔
      ∏ w : InfinitePlace L, s w = 1 := by
    simpa using hs
  obtain ⟨x, y, hx_sign, hxy⟩ := exists_sign_eq_principalIdele_mul_adeleNorm hs_one
  have h_one : principalIdele (x.map (maximalRealSubfield L).subtype) * (y * star y) = 1 := by
    rw [← map_finAdeleIncl_principalIdele_mul_adeleNorm, ← hxy, map_one]
  exact ⟨_, y, hx_sign, h_one⟩

/-- If `a ∈ Lˣ` has `ā = a` and `a z z̄ = 1` for a finite idele `z`, then `∏ w, Φ w a` is
positive. -/
lemma prod_Φ_pos_of_principalIdele_mul_norm_eq_one {a : Lˣ} {z : (𝔸f L)ˣ}
    (ha : star a.val = a.val) (haz : principalIdele a * (z * star z) = 1) :
    0 < ∏ w : InfinitePlace L, Φ w a.val := by
  let K : Subfield L := maximalRealSubfield L
  algebraize [Ω.fieldEmb L]
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar Gal(Ω/K), IsProGalois (ker χ) L Ω := exists_char_isProGalois_ker
  -- `a` comes from `a₀ ∈ Kˣ`, and `a₀` times the norm of `z` is `1`, as base change is injective
  have h_mem : a.val ∈ K := mem_maximalRealSubfield_iff_star_eq.mpr ha
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : Kˣ, a₀.map K.subtype = a :=
    ⟨mk0 ⟨a.val, h_mem⟩ (by simp [Subtype.ext_iff]), ext rfl⟩
  have h_one : principalIdele a₀ * z.map (adeleNorm K L) = 1 := by
    apply map_injective (f := (finAdeleIncl K L).toMonoidHom) (adeleMap_injective _)
    rw [map_finAdeleIncl_principalIdele_mul_adeleNorm, haz, map_one]
  -- `χ` kills norms, so it kills the symbol of `a₀`
  have h_symbol : abelianLift χ (artinMap Gal(Ω/K) (principalIdele a₀)) = 1 := by
    simpa using congrArg (fun y ↦ abelianLift χ (artinMap Gal(Ω/K) y)) h_one
  exact (abelianLift_artinMap_eq_one_iff_prod_pos a₀).mp h_symbol

/-! ### The restriction of a splitting character to the ideles of the real subfield -/

section Restriction

open _root_.ComplexConjugate

variable {E : Type} [Field E] [CMType E]

variable (E) in
/-- The idele `x` of `E` lies in `F^× N(𝔸_E^×)`, for the maximal real subfield `F` of `E`: it
is `a z z̄` for an element `a` of `E^×` fixed by conjugation and an idele `z` of `E`. Here
`a.map toAdele` is `a` as a principal idele, and `star` is complex conjugation. -/
def IsRealTimesNorm (x : (𝔸 E)ˣ) : Prop :=
  ∃ (a : Eˣ) (z : (𝔸 E)ˣ), star (a : E) = a ∧ x = a.map (toAdele (E := E)) * (z * star z)

open scoped _root_.Classical in
variable (E) in
/-- The quadratic character `η` of `E/F`, for the maximal real subfield `F` of `E`. The ideles of
`F` are the ideles of `E` fixed by conjugation; `η` is `1` on `F^× N(𝔸_E^×)` and `-1` on the other
ideles of `F`. Its values at ideles of `E` that conjugation moves are not used. At a finite place
`w = w̄`, `η` is `-1` at some finite idele `t` fixed by conjugation that is `1` at the other finite
places and at infinity (`exists_quadraticIdeleChar_eq_neg_one`). -/
noncomputable def quadraticIdeleChar (x : (𝔸 E)ˣ) : ℂ :=
  if IsRealTimesNorm E x then 1 else -1

lemma val_fst_apply_ne_zero (x : (𝔸 E)ˣ) (w : InfinitePlace E) : (x : 𝔸 E).1 w ≠ 0 := by
  have h_mul : (x : 𝔸 E).1 w * ((x⁻¹ : (𝔸 E)ˣ) : 𝔸 E).1 w = 1 :=
    congrFun (congrArg Prod.fst x.mul_inv) w
  exact left_ne_zero_of_mul_eq_one h_mul

/-- Let `w = w̄` be a finite place of `E`, above the place `v` of the maximal real subfield `F`. The
quadratic character `η` of `E/F` is not trivial on `F_v^×`: it is `-1` at some finite idele `t` that
is fixed by conjugation and has the component `1` at all finite places other than `w`. Here
`finIdeleIncl t` is the idele with finite part `t` and components `1` at infinity.

This is part of the local description of `η` in class field theory: non-triviality at a non-split
finite place only, without identifying the kernel on `F_v^×` with the local norms. -/
lemma exists_quadraticIdeleChar_eq_neg_one {w : FinPlace E} (hw : star w = w) :
    ∃ t : (𝔸f E)ˣ, star (finIdeleIncl t) = finIdeleIncl t ∧
      (∀ u : FinPlace E, u ≠ w → t.val u = 1) ∧ quadraticIdeleChar E (finIdeleIncl t) = -1 := by
  -- Let `χ` cut out `E` over `K = F`, and let `x ∈ F_v^×` have a symbol that `χ` does not kill.
  let K : Subfield E := maximalRealSubfield E
  algebraize [Ω.fieldEmb E]
  obtain ⟨χ, hχ⟩ := exists_char_isProGalois_ker (L := E)
  obtain ⟨x, hx⟩ : ∃ x : (LocField (w.below K))ˣ,
      abelianLift χ (artinAt Gal(Ω/K) (w.below K) x) ≠ 1 :=
    exists_abelianLift_artinAt_ne_one hw
  -- `t` is the base change of the idele of `x`; only `w` lies above `w.below K`
  let t : (𝔸f E)ˣ := Units.map (finAdeleIncl K E).toMonoidHom (locIdele (w.below K) x)
  have ht_star : star t.val = t.val := by
    have h_mem : t.val ∈ Set.range (finAdeleIncl K E) := ⟨(locIdele (w.below K) x).val, rfl⟩
    exact mem_range_finAdeleIncl_iff.mp h_mem (complexConj E)
  have ht_star_idele : star (finIdeleIncl t) = finIdeleIncl t :=
    Units.ext (Prod.ext (star_one _) ht_star)
  suffices h_not : ¬ IsRealTimesNorm E (finIdeleIncl t) by
    refine ⟨t, ht_star_idele, fun u hu ↦ ?_, by rw [quadraticIdeleChar, ite_eq_right h_not]⟩
    have h_below : u.below K ≠ w.below K := by
      intro h_eq
      obtain ⟨σ, rfl⟩ : ∃ σ : Gal(E/K), w.comap (σ : E →+* E) = u := exists_gal_comap_eq h_eq.symm
      induction σ using gal_maximalReal_induction
      · exact hu rfl
      · exact hu hw
    show finAdeleIncl K E (locIdele (w.below K) x).val u = 1
    rw [adeleMap_apply _ rfl, locIdele_apply_of_ne h_below, map_one]
  -- If `t = a z z̄`, then `a` is positive at infinity, and `χ` kills the symbol of `x`: that of
  -- `a` by the sign law, and that of a norm.
  rintro ⟨a, z, ha, h_eq⟩
  have h_mem : a.val ∈ K := mem_maximalRealSubfield_iff_star_eq.mpr ha
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : Kˣ, a₀.map K.subtype = a :=
    ⟨mk0 ⟨a.val, h_mem⟩ (by simp [Subtype.ext_iff]), ext rfl⟩
  have h_pos (τ : InfinitePlace E) : 0 < Φ τ (a₀.val : E) := by
    have h_inf : (1 : ℂ) = Φ τ (a₀.val : E) * ((z : 𝔸 E).1 τ * star ((z : 𝔸 E).1 τ)) :=
      congrFun (congrArg (fun y : (𝔸 E)ˣ ↦ (y : 𝔸 E).1) h_eq) τ
    rw [eq_inv_of_mul_eq_one_left h_inf.symm, _root_.inv_pos]
    exact mul_star_self_pos (IsRegular.of_ne_zero (val_fst_apply_ne_zero z τ))
  let y : (𝔸f E)ˣ := z.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have h_fin : locIdele (w.below K) x = principalIdele a₀ * y.map (adeleNorm K E) := by
    apply map_injective (f := (finAdeleIncl K E).toMonoidHom) (adeleMap_injective _)
    rw [map_finAdeleIncl_principalIdele_mul_adeleNorm]
    exact Units.ext (congrArg (fun y : (𝔸 E)ˣ ↦ (y : 𝔸 E).2) h_eq)
  have h_symbol : abelianLift χ (artinMap Gal(Ω/K) (principalIdele a₀)) = 1 :=
    (abelianLift_artinMap_eq_one_iff_prod_pos a₀).mpr (prod_pos fun τ _ ↦ h_pos τ)
  apply hx
  rw [← artinMap_locIdele, h_fin, map_mul, map_mul, h_symbol, abelianLift_artinMap_adeleNorm,
    mul_one]

/-- If `a z z̄` is fixed by conjugation, for `a ∈ E^×` and a finite idele `z`, then so is `a`. -/
lemma star_eq_of_star_principalIdele_mul_norm {a : Eˣ} {z : (𝔸f E)ˣ}
    (h_star : star (principalIdele a * (z * star z)) = principalIdele a * (z * star z)) :
    star (a : E) = a := by
  -- Conjugation fixes the norm `z z̄`, a unit, which then cancels.
  have h_alg : algebraMap E (𝔸f E) (star (a : E)) * ↑(z * star z) =
      algebraMap E (𝔸f E) a * ↑(z * star z) := by
    simpa [mul_comm] using congrArg Units.val h_star
  exact (algebraMap E (𝔸f E)).injective ((Units.mul_left_inj (z * star z)).mp h_alg)

/-- A splitting character `υ` is `1` on the ideles `a z z̄` of `IsRealTimesNorm`: it is trivial
on `E^×`, and `υ(z̄) = υ(z)⁻¹`. -/
lemma upsilon_eq_one_of_isRealTimesNorm [SplittingChar E] {x : (𝔸 E)ˣ}
    (hx : IsRealTimesNorm E x) : υ.val x = 1 := by
  obtain ⟨a, z, -, rfl⟩ := hx
  rw [map_mul, map_mul, υ_star, mul_inv_cancel, mul_one, upsilon_toAdele]

/-- If a real number `t` has the sign `s = ±1`, then `t / |t| = s` in `ℂ`. -/
lemma ofReal_div_norm_eq_of_sign {t : ℝ} {s : ℤˣ} (h_sign : 0 < ((s : ℤ) : ℝ) * t) :
    (t : ℂ) / ‖(t : ℂ)‖ = ((s : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp_all [abs_of_pos, ne_of_gt]
  · simp_all [abs_of_neg, ne_of_lt]

/-- Let `r` be an idele of `E` with real components at infinity and finite part `1`, on which the
splitting character `υ` is `1`. Then the signs `s w` of its components at infinity have product
`1`. -/
lemma exists_signs_of_upsilon_eq_one [SplittingChar E] {r : (𝔸 E)ˣ}
    (h_real : ∀ w : InfinitePlace E, (((r : 𝔸 E).1 w).re : ℂ) = (r : 𝔸 E).1 w)
    (hr_fin : (r : 𝔸 E).2 = 1) (h_one : υ.val r = 1) :
    ∃ s : InfinitePlace E → ℤˣ, ∏ w : InfinitePlace E, s w = 1 ∧
      ∀ w : InfinitePlace E, 0 < ((s w : ℤ) : ℝ) * ((r : 𝔸 E).1 w).re := by
  let s : InfinitePlace E → ℤˣ := fun w ↦ if 0 < ((r : 𝔸 E).1 w).re then 1 else -1
  have h_r_sign (w : InfinitePlace E) : 0 < ((s w : ℤ) : ℝ) * ((r : 𝔸 E).1 w).re := by
    have h_ne : ((r : 𝔸 E).1 w).re ≠ 0 := fun h_zero ↦
      val_fst_apply_ne_zero r w (by rw [← h_real w, h_zero, ofReal_zero])
    rcases h_ne.lt_or_gt with h_neg | h_pos
    · simp [s, h_neg.not_gt, h_neg]
    · simp [s, h_pos]
  have h_mem : r.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units := by
    convert one_mem (Ô E).units
    exact Units.ext hr_fin
  -- `υ_unit` computes `υ(r) = 1` as the product of the signs
  have h_prod : ∏ w : InfinitePlace E, ((s w : ℤ) : ℂ) = 1 :=
    calc ∏ w : InfinitePlace E, ((s w : ℤ) : ℂ)
        = ∏ w : InfinitePlace E, (r : 𝔸 E).1 w / ‖(r : 𝔸 E).1 w‖ :=
          prod_congr rfl fun w _ ↦ by
            simpa [h_real] using (ofReal_div_norm_eq_of_sign (h_r_sign w)).symm
      _ = (υ.val r : ℂ) := (υ_unit r h_mem).symm
      _ = 1 := by rw [h_one, Circle.coe_one]
  refine ⟨s, Units.ext ?_, h_r_sign⟩
  push_cast
  exact_mod_cast h_prod

/-- Let `r` be an idele of `E` fixed by conjugation (an idele of the maximal real subfield), with
finite part `1`, on which the splitting character `υ` is `1`. Then `r = b v v̄` for some `b ∈ E^×`
fixed by conjugation and some idele `v` (`IsRealTimesNorm`). -/
lemma isRealTimesNorm_of_finPart_eq_one [SplittingChar E] {r : (𝔸 E)ˣ} (hr : star r = r)
    (hr_fin : (r : 𝔸 E).2 = 1) (h_one : υ.val r = 1) : IsRealTimesNorm E r := by
  -- The components of `r` at infinity are real, and `υ(r) = 1` is the product of their signs.
  -- Some `b ∈ E^×` fixed by conjugation has these signs, and `r / b` is `v v̄` for the idele `v`
  -- with the square roots of the positive reals `r_w / b_w` at infinity.
  have h_real (w : InfinitePlace E) : (((r : 𝔸 E).1 w).re : ℂ) = (r : 𝔸 E).1 w := by
    have h_conj : conj ((r : 𝔸 E).1 w) = (r : 𝔸 E).1 w := by
      simpa using congrFun (congrArg (fun y : (𝔸 E)ˣ ↦ (y : 𝔸 E).1) hr) w
    exact conj_eq_iff_re.mp h_conj
  obtain ⟨s, h_prod, h_r_sign⟩ := exists_signs_of_upsilon_eq_one h_real hr_fin h_one
  -- some `b ∈ E^×` has the signs `s`, and `b u ū = 1` for a finite idele `u`
  obtain ⟨b, u, h_signs, h_u⟩ := exists_sign_principalIdele_mul_norm_eq_one h_prod
  have hb : star (b : E) = b :=
    star_eq_of_star_principalIdele_mul_norm (z := u) (by rw [h_u, star_one])
  have h_b_real (w : InfinitePlace E) : ((Φ w b).re : ℂ) = Φ w b :=
    conj_eq_iff_re.mp (by rw [starRingEnd_apply, ← map_star_complex, hb])
  have h_b_sign (w : InfinitePlace E) : 0 < ((s w : ℤ) : ℝ) * (Φ w b).re := by
    simpa [mk_Φ] using (pos_iff.mp (h_signs (Φ w))).1
  have h_ratio_pos (w : InfinitePlace E) : 0 < ((r : 𝔸 E).1 w).re / (Φ w b).re := by
    simpa [mul_div_mul_left] using div_pos (h_r_sign w) (h_b_sign w)
  -- `r = b v v̄`, with `v` the square roots of `r / b` at infinity and `u` at the finite places
  let q (w : InfinitePlace E) : ℝ := √(((r : 𝔸 E).1 w).re / (Φ w b).re)
  have hq_ne (w : InfinitePlace E) : (q w : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (h_ratio_pos w))
  let v : 𝔸 E := (fun w ↦ (q w : ℂ), (u : 𝔸f E))
  have hv : IsUnit v :=
    Prod.isUnit_iff.mpr ⟨Pi.isUnit_iff.mpr fun w ↦ (hq_ne w).isUnit, u.isUnit⟩
  have h_inf (w : InfinitePlace E) :
      (r : 𝔸 E).1 w = Φ w b * ((q w : ℂ) * conj (q w : ℂ)) := by
    have h_ne_b : (Φ w b).re ≠ 0 := right_ne_zero_of_mul (h_b_sign w).ne'
    rw [conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt (h_ratio_pos w).le]
    nth_rw 1 [← h_real w, ← h_b_real w]
    rw [← ofReal_mul, mul_div_cancel₀ _ h_ne_b]
  refine ⟨b, hv.unit, hb, Units.ext (Prod.ext (funext h_inf) ?_)⟩
  show (r : 𝔸 E).2 = algebraMap E (𝔸f E) b * ((u : 𝔸f E) * star (u : 𝔸f E))
  rw [hr_fin]
  exact congrArg Units.val h_u.symm

/-- Let `υ` be a splitting character of the CM field `E`: a unitary Hecke character with
`υ x̄ = (υ x)⁻¹` that equals `∏ x_τ / |x_τ|` on ideles whose finite part is a unit of `Ô`. Let `x`
be an idele of `E` fixed by conjugation (an idele of the maximal real subfield) with `υ x = 1`. Then
`x = a z z̄` for some `a ∈ E^×` fixed by conjugation and some idele `z` of `E`
(`IsRealTimesNorm`). -/
lemma isRealTimesNorm_of_upsilon_eq_one [SplittingChar E] {x : (𝔸 E)ˣ} (hx : star x = x)
    (h_one : υ.val x = 1) : IsRealTimesNorm E x := by
  -- The finite part of `x` is `a z z̄` with `a ∈ E^×` fixed by conjugation. Divided by
  -- `y = a z z̄`, `x` leaves an idele fixed by conjugation with finite part `1`.
  let finPart : (𝔸 E)ˣ →* (𝔸f E)ˣ := Units.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have h_fin_star : star (finPart x : 𝔸f E) = finPart x := by
    simpa [finPart] using congrArg (fun y : (𝔸 E)ˣ ↦ (y : 𝔸 E).2) hx
  obtain ⟨a, z, h_t⟩ := exists_eq_principalIdele_mul_mul_star_of_star_eq h_fin_star
  have ha : star (a : E) = a :=
    star_eq_of_star_principalIdele_mul_norm (z := z) (by rw [← h_t]; exact Units.ext h_fin_star)
  let ζ : (𝔸 E)ˣ := finIdeleIncl z
  let y : (𝔸 E)ˣ := a.map (toAdele (E := E)) * (ζ * star ζ)
  have hy : IsRealTimesNorm E y := ⟨a, ζ, ha, rfl⟩
  have hy_star : star y = y := Units.ext (by simp [y, ζ, ha, mul_comm])
  have hr_star : star (x / y) = x / y := by
    rw [div_eq_mul_inv, star_mul, star_inv, hx, hy_star, mul_comm]
  have hr_fin : finPart (x / y) = 1 := by
    rw [map_div, div_eq_one, h_t]
    exact Units.ext (by simp [y, ζ, finPart])
  have hr_one : υ.val (x / y) = 1 := by
    rw [map_div, h_one, upsilon_eq_one_of_isRealTimesNorm hy, div_one]
  obtain ⟨b, ρ, hb, h_r⟩ : IsRealTimesNorm E (x / y) :=
    isRealTimesNorm_of_finPart_eq_one hr_star (congrArg Units.val hr_fin) hr_one
  refine ⟨b * a, ρ * ζ, by simp [hb, ha], ?_⟩
  calc x = x / y * y := (div_mul_cancel x y).symm
    _ = (b * a).map (toAdele (E := E)) * (ρ * ζ * star (ρ * ζ)) := by
      rw [h_r]
      apply Units.ext
      simp only [y, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Units.coe_star, map_mul,
        star_mul']
      ring

/-- On an idele `x` of `E` fixed by conjugation, that is, an idele of the maximal real subfield
`F`, a splitting character `υ` equals the quadratic character `η` of `E/F`
(`quadraticIdeleChar`). -/
theorem upsilon_eq_quadraticIdeleChar [SplittingChar E] {x : (𝔸 E)ˣ} (hx : star x = x) :
    (υ.val x : ℂ) = quadraticIdeleChar E x := by
  -- `υ(x)² = υ(x) υ(x̄) = 1`, so `υ(x) = ±1`; and `υ(x) = 1` exactly on `F^× N(𝔸_E^×)`.
  have h_sq : (υ.val x : ℂ) * υ.val x = 1 := by
    have h_mul_star : υ.val x * υ.val (star x) = 1 := by rw [υ_star, mul_inv_cancel]
    rw [hx] at h_mul_star
    exact_mod_cast congrArg (fun c : Circle ↦ (c : ℂ)) h_mul_star
  by_cases h_mem : IsRealTimesNorm E x
  · simp [quadraticIdeleChar, h_mem, upsilon_eq_one_of_isRealTimesNorm h_mem]
  · have h_ne : (υ.val x : ℂ) ≠ 1 := fun h_one ↦
      h_mem (isRealTimesNorm_of_upsilon_eq_one hx (Circle.ext (h_one.trans Circle.coe_one.symm)))
    rw [quadraticIdeleChar, ite_eq_right h_mem]
    exact (mul_self_eq_one_iff.mp h_sq).resolve_left h_ne

/-- Let `E` be a CM field with a CM type, and let `υ` be a splitting character of `E`. That is, `υ`
is a unitary Hecke character with `υ x̄ = (υ x)⁻¹`, and it equals `∏ x_τ / |x_τ|` on ideles whose
finite part is a unit of `Ô`. If `w` is a finite place of `E` with `star w = w` and `ϖ ∈ E_w^×` has
valuation `exp(-1)` (a uniformiser), then `υ` takes the value `-1` on `locFullIdele w ϖ`, the idele
that is `ϖ` at `w` and `1` at every other place. -/
theorem upsilon_locFullIdele_eq_neg_one_of_star_eq [SplittingChar E] (w : FinPlace E)
    (ϖ : (LocField w)ˣ) (hw : star w = w) (hϖ : Valued.v (ϖ : LocField w) = WithZero.exp (-1)) :
    (υ.val (locFullIdele w ϖ) : ℂ) = -1 := by
  -- `υ` is `η` on the ideles fixed by conjugation, so it is `-1` at some `t` that is `1` off `w`.
  obtain ⟨t, ht_star, ht_one, ht⟩ := exists_quadraticIdeleChar_eq_neg_one hw
  have h_value : (υ.val (finIdeleIncl t) : ℂ) = -1 := by
    rw [upsilon_eq_quadraticIdeleChar ht_star, ht]
  -- As `υ` is unramified, its value at `ϖ` is `υ.atUniformizer w`, whose square is `1`, and its
  -- value at `t` is a power of this number.
  have h_ϖ : (υ.val (locFullIdele w ϖ) : ℂ) = υ.atUniformizer w := by
    rw [upsilon_eq_atUniformizer_zpow w (by simp +contextual [locFullIdele])]
    simp [locFullIdele, hϖ]
  have h_sq : υ.atUniformizer w * υ.atUniformizer w = 1 := by
    simpa [hw] using upsilon_atUniformizer_mul_star w
  have h_unit (u : FinPlace E) (hu : u ≠ w) : Valued.v ((finIdeleIncl t).val.2 u) = 1 :=
    (congrArg Valued.v (ht_one u hu)).trans (map_one Valued.v)
  rw [h_ϖ]
  refine (mul_self_eq_one_iff.mp h_sq).resolve_left fun h_one ↦ ?_
  norm_num [upsilon_eq_atUniformizer_zpow w h_unit, h_one] at h_value

/-- A splitting character is `-1` at the chosen uniformiser at a finite place `w = w̄`. -/
lemma upsilon_atUniformizer_eq_neg_one [SplittingChar E] (w : FinPlace E) (hw : star w = w) :
    υ.atUniformizer w = -1 :=
  upsilon_locFullIdele_eq_neg_one_of_star_eq w (uniformizer w) hw (v_uniformizer w)

end Restriction

end CMTypeField

end New.Cohomology

/-!
## Existence of a splitting character

`New.nonempty_splittingChar` constructs a splitting character `New.SplittingChar E` of a CM field
`E` that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`) and in which every
root of unity is `δ / δ̄` for a unit `δ` of `𝓞 E` with `∏ w, Φ w δ = 1`.

The adeles `New.𝔸 E` have one factor `ℂ` for each infinite place, in which `E` is embedded by the
chosen embedding `Φ w` of `New.CMType`.
-/

section SplittingCharExists

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexOrder _root_.NumberField.Embeddings _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Function _root_.Function _root_.Submonoid

/-- Suppose that every root of unity of `E` is `δ / δ̄` for a unit `δ` of `𝓞 E` with
`∏ w, Φ w δ = 1`. Let `x = y b b̄` for `y ∈ E^×` and an idele `b` of `E`, where the finite part
of `x` is a unit at every finite place. Then `∏_w x_w / |x_w| = 1`, over the infinite places `w`. -/
lemma New.prod_div_norm_eq_one_of_mem_idelesUnitOff {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E]
    (hE : ∀ y : E, IsOfFinOrder y → ∃ δ : (𝓞 E)ˣ,
      ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ)
    {y : Eˣ} {b x : (𝔸 E)ˣ} (hx_eq : Units.map toAdele.toMonoidHom y * (b * star b) = x)
    (hx_unit : x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ idelesUnitOff ∅) :
    ∏ w : InfinitePlace E, (x : 𝔸 E).1 w / ‖(x : 𝔸 E).1 w‖ = 1 := by
  -- `y` and `ȳ` have the same valuations, so `ȳ / y` is a root of unity, `δ / δ̄` by `hE`. Then
  -- `a = y δ` is real and the finite part of `a b b̄` is a norm, so `∏ Φ w a > 0` by class field
  -- theory for `E/E⁺`. As `b b̄ > 0` at infinity and `∏ Φ w δ = 1`, the product is
  -- `∏ Φ w a / |∏ Φ w a| = 1`.
  rw [← hx_eq] at hx_unit
  have h_val (w : FinPlace E) : w.valuation E (y : E) *
      (Valued.v ((b : 𝔸 E).2 w) * Valued.v ((b : 𝔸 E).2 (star w))) = 1 := by
    simpa using mem_idelesUnitOff.mp hx_unit w (Set.notMem_empty w)
  -- `ȳ / y` is an algebraic integer whose conjugates all have absolute value 1, so a root of unity
  have h_int : IsIntegral ℤ (star (y : E) / y) := by
    refine algebraMap_mem_Ô.mp (mem_Ô.mpr fun w ↦ ?_)
    have h_star : w.valuation E (star (y : E)) *
        (Valued.v ((b : 𝔸 E).2 (star w)) * Valued.v ((b : 𝔸 E).2 w)) = 1 := by
      simpa using (v_star_apply _ w).trans
        (mem_idelesUnitOff.mp hx_unit (star w) (Set.notMem_empty (star w)))
    suffices h_ratio : w.valuation E (star (y : E)) / w.valuation E (y : E) ≤ 1 by
      simpa using h_ratio
    rw [eq_inv_of_mul_eq_one_left h_star, eq_inv_of_mul_eq_one_left (h_val w), mul_comm]
    exact div_self_le_one _
  obtain ⟨n, hn_pos, h_pow⟩ := pow_eq_one_of_norm_eq_one E ℂ h_int fun φ ↦ by simp
  obtain ⟨δ, hδ_prod, h_yδ⟩ := hE _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, h_pow⟩)
  -- `a = y δ` is real, and the finite part of `a b b̄`, a real unit, is a norm `t̄ t`
  let a : Eˣ := mk0 ((y : E) * δ) (by simp)
  have ha_real : star (a : E) = a := by simpa [a, field] using h_yδ
  let u : 𝔸f E := (toAdele (a : E) * (b * star b)).2
  have h_fin_star : star u = u := by simp [u, ha_real, mul_comm]
  have h_fin_unit (w : FinPlace E) : Valued.v (u w) = 1 := by
    simpa [u, a, w.valuation_eq_one_iff_notMem.mpr, w.asIdeal.notMem_of_isUnit] using h_val w
  obtain ⟨t, ht⟩ := exists_unit_star_mul_self_eq h_fin_star h_fin_unit
  -- So `a z z̄ = 1` for the finite idele `z = b / t`, which forces `0 < ∏ Φ w a`
  let z : (𝔸f E)ˣ :=
    b.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) / t.map (Ô E).subtype.toMonoidHom
  have h_az : principalIdele a * (z * star z) = 1 := by
    rw [star_div, div_mul_div_comm, mul_div, div_eq_one, Units.ext_iff, eq_comm, mul_comm]
    exact ht
  have h_pos : 0 < ∏ w : InfinitePlace E, Φ w (a : E) :=
    prod_Φ_pos_of_principalIdele_mul_norm_eq_one ha_real h_az
  -- each factor is that of `Φ w y`, as `b_w b̄_w = ‖b_w‖² > 0`; and `∏ Φ w y = ∏ Φ w a`
  have h_factor (w : InfinitePlace E) :
      (x : 𝔸 E).1 w / ‖(x : 𝔸 E).1 w‖ = Φ w (y : E) / ‖Φ w (y : E)‖ := by
    have hb : (b : 𝔸 E).1 w ≠ 0 := val_fst_apply_ne_zero b w
    simp [← hx_eq, mul_conj', field]
  have h_prod_a : ∏ w : InfinitePlace E, Φ w (a : E) = ∏ w : InfinitePlace E, Φ w (y : E) := by
    simp [a, prod_mul_distrib, hδ_prod]
  calc _ = ∏ w : InfinitePlace E, Φ w (y : E) / ‖Φ w (y : E)‖ := prod_congr rfl fun w _ ↦ h_factor w
    _ = (∏ w : InfinitePlace E, Φ w (a : E)) / ‖∏ w : InfinitePlace E, Φ w (a : E)‖ := by
      rw [prod_div_distrib, h_prod_a, norm_prod, ofReal_prod]
    _ = 1 := by rw [norm_of_nonneg' h_pos.le, div_self h_pos.ne']

/-- Let `E` be a CM field with a CM type `Φ` (a complex embedding `Φ w` inducing each infinite place
`w`) that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`). Suppose every
root of unity `y` of `E` (written `IsOfFinOrder y`) equals `δ / δ̄` for some unit `δ` of `𝓞 E` with
`∏ w, Φ w δ = 1`. Then `E` has a splitting character (`New.SplittingChar`), that is, a unitary Hecke
character `υ` of `E` with `υ x̄ = (υ x)⁻¹` that equals `∏ x_τ / |x_τ|` (over the infinite places) on
ideles whose finite part is a unit of `Ô`. -/
lemma New.nonempty_splittingChar {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    (hE : ∀ y : E, IsOfFinOrder y → ∃ δ : (𝓞 E)ˣ,
      ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ) :
    Nonempty (SplittingChar E) := by
  -- Let `S x = ∏ x_w / |x_w|`, `U` the ideles that are units at all finite places, and `R` the
  -- group of the `y b b̄` with `y ∈ Eˣ`. Once `S = 1` on `U ∩ R`, the restriction of `S` to `U`
  -- extends to a character of the ideles that is trivial on `R`, as the circle is divisible.
  have h_ne (x : (𝔸 E)ˣ) (w : InfinitePlace E) : (x : 𝔸 E).1 w ≠ 0 := val_fst_apply_ne_zero x w
  -- `S` lies on the unit circle, is multiplicative and is continuous
  let phase (x : (𝔸 E)ˣ) : ℂ := ∏ w : InfinitePlace E, (x : 𝔸 E).1 w / ‖(x : 𝔸 E).1 w‖
  have h_phase_mem (x : (𝔸 E)ˣ) : phase x ∈ Submonoid.unitSphere ℂ := by
    simp [phase, Submonoid.unitSphere, prod_eq_zero_iff, h_ne]
  have h_phase_mul (x y : (𝔸 E)ˣ) : phase (x * y) = phase x * phase y := by
    simp [phase, mul_div_mul_comm, prod_mul_distrib]
  have h_phase_cont : Continuous fun x : (𝔸 E)ˣ ↦ (⟨phase x, h_phase_mem x⟩ : Circle) := by
    fun_prop (disch := aesop)
  let S : (𝔸 E)ˣ →ₜ* Circle :=
    ⟨.mk' (fun x ↦ ⟨phase x, h_phase_mem x⟩) fun x y ↦ Subtype.ext (h_phase_mul x y), h_phase_cont⟩
  let U : Subgroup (𝔸 E)ˣ :=
    (idelesUnitOff ∅).comap (Units.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)))
  let R : Subgroup (𝔸 E)ˣ :=
    ((Units.map toAdele.toMonoidHom).coprod (MonoidHom.id (𝔸 E)ˣ * starMulAut.toMonoidHom)).range
  have h_glue (x : (𝔸 E)ˣ) (hU : x ∈ U) (hR : x ∈ R) : S x = 1 := by
    obtain ⟨⟨y, b⟩, hx_eq : Units.map toAdele.toMonoidHom y * (b * star b) = x⟩ := hR
    have h_phase : phase x = 1 := New.prod_div_norm_eq_one_of_mem_idelesUnitOff hE hx_eq hU
    exact Circle.ext (h_phase.trans Circle.coe_one.symm)
  let h_divisible : DivisibleBy (Additive Circle) ℤ :=
    Surjective.divisibleBy (fun t : ℝ ↦ .ofMul (exp t)) exp_surjective exp_zsmul
  obtain ⟨υ, hυR, hυ⟩ : ∃ υ : (𝔸 E)ˣ →* Circle, R ≤ υ.ker ∧ ∀ x : U, υ x = S x :=
    exists_monoidHom_extend U.subtype (S.domRestrict U) R fun x hR ↦ h_glue x x.property hR
  -- `υ` is continuous because it agrees with `S` on the open subgroup `U`.
  have h_open : IsOpen (U : Set (𝔸 E)ˣ) :=
    (isOpen_idelesUnitOff ∅).preimage (continuous_snd.units_map _)
  have hυU : Set.EqOn υ S U := fun x hx ↦ hυ ⟨x, hx⟩
  have h_cont : Continuous υ := continuous_of_continuousAt_one υ
    (h_open.continuousOn_iff.mp (S.continuous.continuousOn.congr hυU) U.one_mem)
  -- `υ` is trivial on `Eˣ ≤ R`, equals `S` on `U`, and `υ x * υ x̄ = 1`, as `x x̄ ∈ R`.
  refine ⟨{ υ := ⟨⟨υ, h_cont⟩, ?_⟩, υ_unit := fun x hx ↦ ?_, υ_star := fun x ↦ ?_ }⟩
  · -- a principal idele `x = y` lies in `R`, as the image of `(y, 1)`
    rintro x ⟨y, hy⟩
    have hy_ne : y ≠ 0 := fun hy_zero ↦ x.ne_zero (by simp [← hy, hy_zero])
    have hx_mem : x ∈ R := ⟨(Units.mk0 y hy_ne, 1), Units.ext (by simpa using hy)⟩
    exact MonoidHom.mem_ker.mp (hυR hx_mem)
  · exact congrArg ((↑) : Circle → ℂ) (hυU (idelesUnitOff_empty.ge hx))
  · have h_mem : x * star x ∈ R := ⟨(1, x), by simp⟩
    exact eq_inv_of_mul_eq_one_right ((map_mul υ x (star x)).symm.trans (hυR h_mem))

end SplittingCharExists

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

section SumOfTwoSquares

open _root_.Algebra _root_.QuadraticAlgebra _root_.GRHReadable.Set _root_.Set _root_.NumberField

/-- Hasse principle for sums of two squares: a totally positive element `x` of a number field `M`
that is a limit of sums of two squares in the completion at each finite place is a sum of two
squares. Sums of two squares are written as norms from `M[X] / (X² + 1)`. -/
lemma New.exists_norm_eq_of_forall_mem_closure {M : Type} [Field M] [NumberField M] {x : M}
    (hx_pos : IsTotallyPositive x)
    (h_local : ∀ w : FinPlace M, algebraMap M (LocField w) x ∈
      closure (range fun z : QuadraticAlgebra M (-1) 0 ↦ algebraMap M (LocField w) z.norm)) :
    ∃ z : QuadraticAlgebra M (-1) 0, z.norm = x := by
  -- If `-1` is a square in `M`, every element is a sum of two squares.
  obtain ⟨r, hr⟩ | h_square := Classical.em (∃ r : M, r ^ 2 = -1 + 0 * r)
  · refine ⟨⟨x + 4⁻¹, (x - 4⁻¹) * r⟩, ?_⟩
    rw [norm_def]
    linear_combination (x - 4⁻¹) ^ 2 * hr
  obtain rfl | hx_ne := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  -- Otherwise `M(√-1)` is a quadratic extension of `M`, and Hasse's norm theorem applies.
  have : Fact (∀ r : M, r ^ 2 ≠ -1 + 0 * r) := ⟨not_exists.1 h_square⟩
  have : NumberField (QuadraticAlgebra M (-1) 0) := .of_module_finite M _
  have : IsQuadraticExtension M (QuadraticAlgebra M (-1) 0) := .mk (finrank_eq_two (-1 : M) 0)
  have norm_eq (z : QuadraticAlgebra M (-1) 0) : norm M z = z.norm := det_toLinearMap_eq_norm z
  obtain ⟨z, hz⟩ : ∃ z : (QuadraticAlgebra M (-1) 0)ˣ, z.map (norm M) = .mk0 x hx_ne :=
    hasse_norm _ (by simpa [norm_eq] using h_local) hx_pos
  exact ⟨z, (norm_eq z).symm.trans (congrArg Units.val hz)⟩

/-- Let `E` be a CM field with a primitive root of unity of order `5040` and maximal real subfield
`F`. The norm to `F` of an element of `E` is a sum of two squares in `F`. -/
lemma New.exists_norm_eq_sq_add_sq {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (x : E) :
    ∃ a b : maximalRealSubfield E, norm (maximalRealSubfield E) x = a ^ 2 + b ^ 2 := by
  -- As `E = F(I)` with `I² = -1`, the norm of `x = a + b I` is `a² + b²`, with `a = T x` and
  -- `-b = T (x * I)`.
  obtain ⟨I, hI, hI_star⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  have hI_sq : (I : E) * I = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hI
  have hI_conj : star (I : E) = -I := by simpa using congrArg (algebraMap (𝓞 E) E) hI_star
  let T (y : E) : maximalRealSubfield E := trace (maximalRealSubfield E) E (y / 2)
  have hT (y : E) : (T y : E) = (y + star y) / 2 := by
    simp [T, trace_maximalRealSubfield_eq_add_star, add_div]
  refine ⟨T x, T (x * I), Subtype.ext ?_⟩
  push_cast
  rw [norm_maximalRealSubfield_eq_mul_star, hT, hT, star_mul', hI_conj]
  linear_combination (-(x - star x) ^ 2 / 4) * hI_sq

/-- Let `E` be a CM field with a primitive root of unity of order `5040` and maximal real subfield
`F`, and let `u` be a finite place of `E` above the place `v` of `F`. Let `a` be a finite adele of
`E` that is fixed by conjugation and is a unit at every place. If the component of `a` at `u` is an
element `s` of `F`, then `s` is a limit of norms from `E` in the completion of `F` at `v`. -/
lemma New.mem_closure_range_norm_of_apply_eq {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {a : 𝔸f E} (ha_real : star a = a)
    (ha_unit : ∀ w : FinPlace E, Valued.v (a w) = 1) {u : FinPlace E}
    {v : FinPlace (maximalRealSubfield E)}
    (hu : u.comap (algebraMap (maximalRealSubfield E) E) = v) {s : maximalRealSubfield E}
    (ha_u : a u = algebraMap E (u.adicCompletion E) (algebraMap (maximalRealSubfield E) E s)) :
    algebraMap (maximalRealSubfield E) (LocField v) s ∈ closure (range fun x : E ↦
      algebraMap (maximalRealSubfield E) (LocField v) (norm (maximalRealSubfield E) x)) := by
  -- The adele `a` is a norm `ȳ y`, so `s` is the component at `v` of the norm of `ȳ` to `F`.
  obtain ⟨y, hy⟩ := exists_unit_star_mul_self_eq ha_real ha_unit
  have norm_y : adeleNorm (maximalRealSubfield E) E (star y) v =
      algebraMap (maximalRealSubfield E) (LocField v) s := by
    apply (locMap _ hu).injective
    simp [hy, ha_u, ← adeleMap_apply, Cohomology.finAdeleIncl_adeleNorm_eq_mul_star]
  rw [← norm_y]
  exact adeleNorm_mem_closure

end SumOfTwoSquares

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Cohomology _root_.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Function _root_.Function

-- `s` gives the signs of a space at the infinite places.
variable {E : Type} {n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `K` be a matrix over `E` that represents `1` over the adeles, into which `toAdele` embeds
`E`, and let `S` be finite. Then the value of `K` at some rational vector has positive real part
under each embedding `Φ w` of the CM type and is a unit at `S.conjClosure`, the places of `S` and
their conjugates. -/
lemma Core.exists_form_pos_and_unit {K : Matrix n n E} (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) {S : Set (FinPlace E)} (hS : S.Finite) :
    ∃ u : Matrix n Unit E,
      (∀ w : InfinitePlace E, 0 < (Φ w ((uᴴ * (K * u)) () ())).re) ∧
      ∀ w ∈ S.conjClosure, w.valuation E ((uᴴ * (K * u)) () ()) = 1 := by
  -- Both conditions define an open set `U` of adeles that contains `1`.
  let U : Set (𝔸 E) := (univ.pi fun _ : InfinitePlace E ↦ {c : ℂ | 0 < c.re}) ×ˢ
    ⋂ w ∈ S.conjClosure, evalAt w ⁻¹' {x : LocField w | Valued.v.restrict x = 1}
  have hU_open : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_re_gt 0).prod <|
      hS.conjClosure.isOpen_biInter fun w _ ↦
      (Valued.isOpen_sphere _ one_ne_zero).preimage (continuous_evalAt w)
  -- Strong approximation: approximate `z` by a rational `u` plus a term supported off `S` and
  -- its conjugate.
  obtain ⟨⟨u, y⟩, h_mem⟩ :=
    (Exchange.denseRange_rat_matrix_add hS.conjClosure.infinite_compl.nonempty 1).exists_mem_open
      (hU_open.preimage (f := fun x : Matrix n Unit (𝔸 E) ↦ (xᴴ * K.map toAdele * x) () ())
        (by fun_prop)) ⟨z, by simp [U, hz]⟩
  refine ⟨u, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · -- At the infinite places the second term is `0`.
    simpa [U, ← Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
      h_mem.1 w (mem_univ w)
  · -- It is `0` at `w` and at its conjugate as well.
    have hw_conj : star w ∈ S.conjClosure := by simpa [conjClosure, or_comm] using hw
    simpa [U, hw, hw_conj, idem_apply, -compl_union, -mem_union, ← Matrix.map_mul,
      Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using mem_iInter₂.1 h_mem.2 w hw

/-- If `uᴴ u = 1`, and `u` and `uᴴ` are eigenvectors of `D` with eigenvalue `c`, then shearing by
`1 + u ρ` adds `c (u ρ + (u ρ)ᴴ + ρᴴ ρ)` to `D`. -/
lemma Core.conjTranspose_one_add_mul_mul_self {R : Type*} [CommRing R] [StarRing R] {c : R}
    {D : Matrix n n R} {u : Matrix n Unit R} (hu : uᴴ * u = 1) (h_column : D * u = c • u)
    (h_row : uᴴ * D = c • uᴴ) (ρ : Matrix Unit n R) :
    (1 + u * ρ)ᴴ * D * (1 + u * ρ) = D + c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) := by
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D u,
    ← Matrix.mul_assoc uᴴ u, h_column, h_row, hu]
  abel

end New

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.IntegralParameter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral series rings 𝔬[[T]], congruence parts of power series, a functional equation

Let `𝔬` (`New.valRingCp p`) be the valuation ring of `ℂ_[p]`, and let `𝔬[[X]]` be the range of the
inclusion `New.seriesToCp` into `ℂ_[p]⟦X⟧`. For a series `T = X + ⋯`, the file studies the ring
`𝔬[[T]]` of integral series in `T`. For the coordinate `y` of a CM curve, it shows that `𝔬[[y]]`
contains `x` and is stable under `d/dz`. It then treats the part of a series in the degrees of one
class mod `m`, and the integrality of the solutions of a functional equation `Y(π z) = π G(Y)`.

## Main definitions and results

* `New.IsSeriesGenerator A T`: the series `T = X + ⋯` generates `A`, that is, `A = 𝔬[[T]]`. Such a
  ring is closed under integral scalars. It is closed under `f ↦ f(a X)` when it contains `T(a X)`.
  Its elements whose constant term has norm `1` are invertible. Any series `f = X + ⋯` in `A`
  generates it too (`New.IsSeriesGenerator.of_mem`).
* `New.CMLattice.integralSeriesRing C`: the ring `𝔬[[y]]`. Here `y` (`New.CMLattice.translatedY`)
  and `x` (`New.CMLattice.translatedX`) are the coordinates of the CM curve `y² + a₁ x y = x³ + x`.
  `New.taylorVia ιₚ f` is the Taylor series of `f` at `0` with the p-adic place `ιₚ : ℂ →+* ℂ_[p]`
  applied to the coefficients.
* `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing`,
  `New.CMLattice.derivative_mem_integralSeriesRing`: `𝔬[[y]]` contains `x` and is stable under
  `d/dz`.
* `New.congruencePart_eq_sum`: for `m ≠ 0`, the part of a series in the degrees of one class mod `m`
  is a mean over the `m`-th roots of unity; `New.congruencePart_subst`: taking it commutes with the
  substitution of a series `T` with `T(0) = 0` that has only degrees `≡ 1` mod `m`.
* `New.exists_seriesToCp_eq_of_rescale_eq`: for `0 < |π| < 1`, `q > 1` and `E` integral of order at
  least two, a solution `Y = z + ⋯` of `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral, by induction
  on the degree (`New.mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow`), and `Y - Y ^ q ≡ z` modulo
  `π` (`New.C_dvd_sub_pow_sub_X_of_rescale_eq`).
* `New.dvd_coeff_sub_of_C_dvd_sub_pow_sub_X`: let `π` be a non-unit dividing `p` and `q > 1` a power
  of `p`. If `Y(0) = 0` and `Y - Y ^ q ≡ z` modulo `π`, then `Y ≡ ∑ z ^ q ^ j` modulo `π`.

Notions from other files:
* `New.CMLattice d`: a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`.
* `New.PrimeSevenModEight d`: the number `d` is a prime congruent to `7` modulo `8`.

## Relation to the literature

Known result: elementary facts on power series; the induction is that of the functional equation of
a Lubin–Tate group. Source: Lubin–Tate, Formal complex multiplication in local fields.

The statements on the CM curve use only that `a₁` is integral; `x ∈ 𝔬[[y]]` is Hensel's lemma for
the cubic.
-/

/-! ## Rings of integral series in a generating parameter -/

section IntegralParameter

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace IsSeriesGenerator

variable {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}

/-! ### Properties of `𝔬[[T]]` -/

/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. If
`T(a X)` lies in `B`, then `B` is stable under `f ↦ f(a X)`. -/
lemma rescale_mem (hB : IsSeriesGenerator B T) {a : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hT : rescale a T ∈ B)
    (hf : f ∈ B) : rescale a f ∈ B := by
  -- If `T(a X) = u(T)` and `f = g(T)`, then `f(a X) = (g ∘ u)(T)`.
  have hT₀ : constantCoeff T = 0 := hB.constantCoeff_eq_zero
  obtain ⟨u, hu⟩ := (hB.mem_iff _).1 hT
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  have hu₀ : constantCoeff u = 0 := by
    simpa [hT₀, constantCoeff_seriesToCp] using (congrArg constantCoeff hu).symm
  refine (hB.mem_iff _).2 ⟨subst u g, ?_⟩
  rw [rescale_subst hT₀, hu, subst_seriesToCp_subst hT₀ hu₀]

end IsSeriesGenerator

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-! ### The ring `𝔬[[y]]` of a CM curve -/

variable [PrimeSevenModEight d]

/-- For a `CMLattice` `C` (a lattice `Λ` with a point `t` of order two modulo `Λ`), let
`y = C.translatedY` be the `y`-coordinate of the CM curve `y² + a₁ x y = x³ + x`, where
`x(z) = ℘(z + t) − ℘(t)`. Expand `y` at `z = 0` and apply the `p`-adic place `ιₚ` to its
coefficients to get a series in `ℂ_[p]⟦X⟧`. The ring `C.integralSeriesRing` is the ring `𝔬[[y]]` of
power series in this `y` with coefficients in the ring of integers `𝔬` of `ℂ_[p]`. This ring is
stable under the derivative `d/dz`. -/
lemma derivative_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    d⁄dX ℂ_[p] f ∈ C.integralSeriesRing := by
  obtain ⟨g, rfl⟩ := C.mem_integralSeriesRing.1 hf
  have hy := C.isSeriesGenerator_translatedY (p := p)
  -- Chain rule: `(g ∘ y)' = (g' ∘ y) y'` with `g'` integral and `y' = 1 + 3 x² - a₁ y`.
  rw [derivative_subst (.of_constantCoeff_zero' hy.constantCoeff_eq_zero), derivative_seriesToCp,
    derivative_taylorVia_translatedY, ← smul_eq_C_mul]
  refine mul_mem (C.mem_integralSeriesRing.2 ⟨d⁄dX (valRingCp p) g, rfl⟩) (sub_mem ?_ ?_)
  · exact add_mem (one_mem _)
      (mul_mem (ofNat_mem _ 3) (pow_mem C.taylorVia_translatedX_mem_integralSeriesRing 2))
  · exact hy.smul_mem C.norm_a₁_le_one hy.generator_mem

end CMLattice

end New

end IntegralParameter

/-! ## Congruence parts and integral solutions of a functional equation -/

section SeriesParts

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {m r n : ℕ} {f T : ℂ_[p]⟦X⟧}

/-- The substitution `f ↦ f(a X)` commutes with taking the part in degrees `≡ r` mod `m`. -/
lemma congruencePart_rescale (a : ℂ_[p]) (f : ℂ_[p]⟦X⟧) :
    congruencePart m r (rescale a f) = rescale a (congruencePart m r f) := by
  ext n
  simp [coeff_congruencePart, coeff_rescale]

/-- Let `m ≠ 0`. If `T` has constant term `0` and only degrees `≡ 1` mod `m`, then substituting `T`
commutes with taking the part of a series in the degrees `≡ r` mod `m`. -/
lemma congruencePart_subst {m : ℕ} {T : ℂ_[p]⟦X⟧} [NeZero m] (hT₀ : constantCoeff T = 0)
    (hT : congruencePart m 1 T = T) (r : ℕ) (g : ℂ_[p]⟦X⟧) :
    congruencePart m r (subst T g) = subst T (congruencePart m r g) := by
  obtain ⟨ζ : ℂ_[p], hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
  have hT_subst : HasSubst T := .of_constantCoeff_zero' hT₀
  have h_rescale (i : ℕ) : rescale (ζ ^ i) T = ζ ^ i • T := by
    have h_root : (ζ ^ i) ^ m = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    simpa only [hT, pow_one] using rescale_congruencePart_of_pow_eq_one h_root 1 T
  have h_comm (i : ℕ) : rescale (ζ ^ i) (subst T g) = subst T (rescale (ζ ^ i) g) := by
    rw [rescale_subst hT₀, h_rescale, subst_rescale_eq_subst_smul T hT_subst]
  calc congruencePart m r (subst T g)
      = (m : ℂ_[p])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • subst T (rescale (ζ ^ i) g) := by
        simp only [congruencePart_eq_sum hζ, h_comm]
    _ = subst T (congruencePart m r g) := by
        simp only [congruencePart_eq_sum hζ, ← coe_substAlgHom hT_subst, map_smul, map_sum]

/-- If `T` generates `B`, that is `B = 𝔬[[T]]` with `T = X + ⋯`, then `f ↦ f(T)` is injective. -/
lemma IsSeriesGenerator.subst_injective {T : ℂ_[p]⟦X⟧} {B : Subring ℂ_[p]⟦X⟧}
    (hT : IsSeriesGenerator B T) : (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧).Injective := by
  obtain ⟨Z, hZ₀, hZ : subst Z T = X, -, -⟩ := hT.exists_subst_inverse
  refine Function.LeftInverse.injective (g := subst Z) fun f ↦ ?_
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' hT.constantCoeff_eq_zero)
    (.of_constantCoeff_zero' hZ₀), hZ, X_subst]

end New

end SeriesParts
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IntegralSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The integrality principle in one variable

* `New.CMLattice.mem_span_monomialSection`: a section with integral torsion values is an integral
  combination of monomials; `New.CMLattice.exists_polynomial_of_even` treats even sections.
* `New.CMLattice.exists_taylorVia_eq_theta_pow_mul`: its Taylor series lies in `θ ^ m 𝒪[[y]]`.

Write the section as `θ ^ m (P₀(x) + y P₁(x))`, where `P₁ = 0` if the section is even, and
interpolate at the nodes `x(tᵢ)`, where `tᵢ = t / 2 ^ i` and `i ≥ 1`. The numbers `θ[tᵢ]`, `x'(tᵢ)`
and `x(tᵢ) - x(tⱼ)` for `i ≠ j` are units.

Notions from other files:

For a lattice `Λ = C.Λ` with a point `t = C.t` of order two modulo `Λ`:
* `θ` is the normalised twisted translate of the sigma function `σ` by `t`; it vanishes on `t + Λ`.
* `x = translatedX` is `℘(z + t) - ℘(t)` and `y = translatedY` is `(℘'(z + t) - a₁ x(z)) / 2`, where
  `a₁ = C.a₁` is a constant of `C` with `‖ιₚ a₁‖ ≤ 1`; off `t + Λ`,
  `x' ^ 2 = x (4 x ^ 2 + a₁ ^ 2 x + 4)`.
* `sections m` is the space of theta functions of degree `m`; the monomial of `(a, b, c)` is
  `θ ^ (a + 2 b + 3 c) x ^ b y ^ c` off `t + Λ`, with degree
  `monomialDeg (a, b, c) = a + 2 b + 3 c`, and `spanningExponents m` is the set of triples with
  `c ≤ 1` and `a + 2 b + 3 c = m`.
* The value `G[u]` is the value at `0` of the translate of `G` by `u`, twisted by the degree `m`
  (written `torsionValue m G u`); it is called a torsion value if `u` is a torsion point, and
  `HasIntegralValues` says that all torsion values have norm at most `1` in `ℂ_p`, under the ring
  homomorphism `ιₚ : ℂ →+* ℂ_[p]` fixed by the instance `PadicPlace p`.

## Relation to the literature

Known result: integral expansions of theta functions of CM elliptic curves, at ordinary primes
`p ≥ 5`. Here `p` is arbitrary, but `d` is a prime congruent to `7` modulo `8`. Source: Bannai and
Kobayashi, Algebraic theta functions and the p-adic interpolation of Eisenstein-Kronecker numbers,
Duke Math. J. 153 (2010), 229-295, after Norman and Mazur–Tate.

Known result: for a lattice with complex multiplication, the value of the Siegel function at a
torsion point is a unit if two different prime ideals divide the annihilator of the point. Only the
points `t / 2 ^ i` are treated, by doubling. Source: Ramachandra and Robert; Kubert and Lang,
*Modular Units*.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {f : ℂ → ℂ} {m : ℕ}

/-! ### Sections as polynomials in `x` and `y` -/

/-- If an even function `f` is `θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where `x = translatedX` and
`y = translatedY`, then `P₁ = 0`. -/
lemma eq_zero_of_even_of_eq_theta_pow_mul_eval {P₀ P₁ : Polynomial ℂ} (hf_even : f.Even)
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
      (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z))) : P₁ = 0 := by
  -- As `θ` and `x` are even, the odd part `x' P₁(x) / 2` of the bracket vanishes.
  have h_odd (z : ℂ) (hz : z + C.t ∉ C.Λ) :
      deriv C.translatedX z * P₁.eval (C.translatedX z) = 0 := by
    have h_neg : f z = C.θ z ^ m * (P₀.eval (C.translatedX z) +
        C.translatedY (-z) * P₁.eval (C.translatedX z)) := by
      simpa only [hf_even z, theta_neg, translatedX_neg] using
        h_eq (-z) (by rwa [← theta_eq_zero_iff, theta_neg, theta_eq_zero_iff])
    refine mul_left_cancel₀ (pow_ne_zero m (mt C.theta_eq_zero_iff.1 hz)) ?_
    rw [← translatedY_sub_translatedY_neg]
    linear_combination h_neg - h_eq z hz
  -- Multiply by `x'`, whose square is `x Q(x)`; as `x` takes every value, `X Q P₁ = 0`.
  let Q : Polynomial ℂ := 4 * .X ^ 2 + .C (C.a₁ ^ 2) * .X + 4
  have hQ (c : ℂ) : Q.eval c = 4 * c ^ 2 + C.a₁ ^ 2 * c + 4 := by simp [Q]
  have hQ_ne : Q ≠ 0 := fun h ↦ by simpa [h] using hQ 0
  have h_prod : Polynomial.X * Q * P₁ = 0 := by
    refine Polynomial.funext fun c ↦ ?_
    obtain ⟨z, hz, rfl⟩ := C.exists_translatedX_eq c
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, hQ, Polynomial.eval_zero,
      ← C.deriv_translatedX_sq hz, sq, mul_assoc, h_odd z hz, mul_zero]
  exact (mul_eq_zero_iff_left (mul_ne_zero Polynomial.X_ne_zero hQ_ne)).1 h_prod

/-- An even section of degree `m` is `θ ^ m P(x)` off `t + Λ`, with `x = translatedX` and
`2 i ≤ m` for every term `x ^ i` of `P`. -/
lemma exists_eq_theta_pow_mul_eval_of_even (hf : f ∈ C.sections m) (hf_even : f.Even) :
    ∃ P : Polynomial ℂ, (∀ i : ℕ, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * P.eval (C.translatedX z) := by
  obtain ⟨P₀, P₁, h_deg, -, h_eq⟩ := C.exists_eq_theta_pow_mul_eval hf
  obtain rfl : P₁ = 0 := C.eq_zero_of_even_of_eq_theta_pow_mul_eval hf_even h_eq
  exact ⟨P₀, h_deg, fun z hz ↦ by simpa using h_eq z hz⟩

/-! ### Units at the points `t / 2 ^ i`

The lemmas of this part prove the case of the theorem on Siegel units (Ramachandra, Robert) that is
used. The proof follows the pair `w(u) = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` of elements of `ℂ_p`, that is
`squarePair u`, under doubling. -/

lemma two_pow_mul_halvingPoint (i : ℕ) : 2 ^ i * C.halvingPoint i = C.t :=
  mul_div_cancel₀ C.t (pow_ne_zero i two_ne_zero)

lemma two_mul_halvingPoint_succ (i : ℕ) : 2 * C.halvingPoint (i + 1) = C.halvingPoint i := by
  simp [halvingPoint, pow_succ, field]

lemma two_pow_mul_halvingPoint_mem {i j : ℕ} (hij : i < j) : 2 ^ j * C.halvingPoint i ∈ C.Λ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k + 1 := Nat.exists_eq_add_of_lt hij
  have h_eq : 2 ^ (i + k + 1) * C.halvingPoint i = 2 ^ k * (C.t + C.t) := by
    linear_combination 2 ^ (k + 1) * C.two_pow_mul_halvingPoint i
  simpa only [h_eq] using C.two_pow_mul_two_t_mem k

lemma isTorsion_halvingPoint (i : ℕ) : C.IsTorsion (C.halvingPoint i) :=
  ⟨2 ^ (i + 1), by positivity, mod_cast C.two_pow_mul_halvingPoint_mem (lt_add_one i)⟩

variable [PrimeSevenModEight d]

/-- If `2 ^ j v` is a period and `tⱼ = t / 2 ^ j`, then the pairs `w(tⱼ)` and `w(v)`, where
`w = squarePair`, reduce to distinct points of the projective line (their determinant is a unit):
doubling `j` times takes the first to `(0 : 1)` and the second to `(1 : 0)`. -/
lemma norm_det_squarePair_halvingPoint {j : ℕ} {v : ℂ} (hv : 2 ^ j * v ∈ C.Λ) :
    ‖(C.squarePair (C.halvingPoint j)).1 * (C.squarePair v).2 -
      (C.squarePair (C.halvingPoint j)).2 * (C.squarePair v).1‖ = 1 := by
  have h_norm : ‖(doublingForms (ιₚ C.a₁))^[j] (C.squarePair (C.halvingPoint j))‖ = 1 := by
    rw [← squarePair_two_pow_mul, norm_squarePair_two_pow_mul,
      C.norm_squarePair (C.isTorsion_halvingPoint j), one_pow]
  have h_fst : ((doublingForms (ιₚ C.a₁))^[j] (C.squarePair (C.halvingPoint j))).1 = 0 := by
    rw [← squarePair_two_pow_mul, two_pow_mul_halvingPoint, squarePair_fst_eq_zero_iff]
    exact C.two_t_mem
  have h_snd : ((doublingForms (ιₚ C.a₁))^[j] (C.squarePair v)).2 = 0 := by
    rwa [← squarePair_two_pow_mul, squarePair_snd_eq_zero_iff]
  exact norm_det_eq_one_of_iterate_doublingForms C.norm_a₁_le_one
    (C.norm_squarePair (C.isTorsion_halvingPoint j))
    (C.norm_squarePair ⟨2 ^ j, by positivity, mod_cast hv⟩) h_norm h_fst h_snd

/-- With `tᵢ = t / 2 ^ i` the torsion value `θ[tᵢ₊₁]` is a unit, as `w(tᵢ₊₁)`, where
`w = squarePair`, does not reduce to `w(t₀) = (0 : 1)`.

This is a local analogue of the unit property of Siegel units (Ramachandra, Robert), only for `θ` at
the points `t / 2 ^ (i + 1)`, at the chosen place above `p`, with `d` prime `≡ 7 mod 8`. -/
lemma norm_torsionValue_theta_halvingPoint (i : ℕ) :
    ‖ιₚ (C.torsionValue 1 C.θ (C.halvingPoint (i + 1)))‖ = 1 := by
  have h_zero : (C.squarePair (C.halvingPoint 0)).1 = 0 :=
    C.squarePair_fst_eq_zero_iff.2 (by simpa [halvingPoint] using C.two_t_mem)
  have h_det : ‖(C.squarePair (C.halvingPoint (i + 1))).1‖ *
      ‖(C.squarePair (C.halvingPoint 0)).2‖ = 1 := by
    simpa [h_zero] using
      C.norm_det_squarePair_halvingPoint (C.two_pow_mul_halvingPoint_mem (Nat.succ_pos i))
  have h_le : ‖ιₚ (C.torsionValue 1 C.θ (C.halvingPoint (i + 1)))‖ ≤ 1 :=
    C.hasIntegralValues_theta _ (C.isTorsion_halvingPoint _)
  have h_snd : ‖(C.squarePair (C.halvingPoint 0)).2‖ ≤ 1 :=
    (norm_snd_le _).trans (C.norm_squarePair (C.isTorsion_halvingPoint 0)).le
  rw [show ‖(C.squarePair (C.halvingPoint (i + 1))).1‖ =
    ‖ιₚ (C.torsionValue 1 C.θ (C.halvingPoint (i + 1)))‖ ^ 2 from norm_pow _ _] at h_det
  exact eq_one_of_sq_mul_eq_one (norm_nonneg _) h_le h_snd h_det

/-- Let `C` be a CM lattice (`d` a prime `≡ 7 mod 8`) with point `t` of order two, let
`tᵢ = t / 2 ^ i`, and let `ιₚ : ℂ → ℂ_p` be the chosen `p`-adic place. The torsion value `σ[tᵢ]`
(value at 0 of the degree-1 twisted translate of `C.σ` by `tᵢ`) has norm 1, as `w(tᵢ)`, where
`w = squarePair`, does not reduce to `w(2 t) = (1 : 0)`.

This is a local form of the unit property of Siegel units (Ramachandra, Robert), only at the points
`t / 2 ^ i` of these CM lattices and at the chosen place above `p`. -/
lemma norm_torsionValue_sigma_halvingPoint (i : ℕ) :
    ‖ιₚ (C.torsionValue 1 C.σ (C.halvingPoint i))‖ = 1 := by
  have h_zero : (C.squarePair (C.t + C.t)).2 = 0 := C.squarePair_snd_eq_zero_iff.2 C.two_t_mem
  have h_det : ‖(C.squarePair (C.halvingPoint i)).2‖ * ‖(C.squarePair (C.t + C.t)).1‖ = 1 := by
    simpa [h_zero] using C.norm_det_squarePair_halvingPoint (C.two_pow_mul_two_t_mem i)
  have h_le : ‖ιₚ (C.torsionValue 1 C.σ (C.halvingPoint i))‖ ≤ 1 :=
    C.hasIntegralValues_sigma _ (C.isTorsion_halvingPoint _)
  have h_fst : ‖(C.squarePair (C.t + C.t)).1‖ ≤ 1 :=
    (norm_fst_le _).trans (C.norm_squarePair (.of_mem C.two_t_mem)).le
  rw [show ‖(C.squarePair (C.halvingPoint i)).2‖ =
    ‖ιₚ (C.torsionValue 1 C.σ (C.halvingPoint i))‖ ^ 2 from norm_pow _ _] at h_det
  exact eq_one_of_sq_mul_eq_one (norm_nonneg _) h_le h_fst h_det

/-- The numbers `x(tᵢ₊₁)`, where `x = translatedX` and `tᵢ = t / 2 ^ i`, are distinct modulo the
maximal ideal of the integers of `ℂ_p`. -/
lemma norm_translatedX_halvingPoint_sub {i j : ℕ} (hij : i ≠ j) :
    ‖ιₚ (C.translatedX (C.halvingPoint (i + 1))) -
      ιₚ (C.translatedX (C.halvingPoint (j + 1)))‖ = 1 := by
  wlog h_lt : i < j generalizing i j with h_symm
  · simpa [norm_sub_rev] using h_symm hij.symm (hij.lt_or_gt.resolve_left h_lt)
  let w (k : ℕ) : ℂ_[p] × ℂ_[p] := C.squarePair (C.halvingPoint (k + 1))
  let x (k : ℕ) : ℂ_[p] := ιₚ (C.translatedX (C.halvingPoint (k + 1)))
  have h_fst (k : ℕ) : ‖(w k).1‖ = 1 := by
    simp only [w, squarePair, norm_pow, norm_torsionValue_theta_halvingPoint, one_pow]
  have h_snd (k : ℕ) : (w k).2 = (w k).1 * x k :=
    C.squarePair_snd (C.add_t_notMem_of_norm_eq_one (C.norm_torsionValue_theta_halvingPoint k))
  calc ‖x i - x j‖ = ‖(w j).1 * (w i).1 * (x i - x j)‖ := by simp [h_fst]
    _ = ‖(w j).1 * (w i).2 - (w j).2 * (w i).1‖ := by
      rw [h_snd, h_snd, mul_sub, mul_assoc, mul_right_comm, mul_right_comm (w j).1 (x j)]
    _ = 1 :=
      C.norm_det_squarePair_halvingPoint (C.two_pow_mul_halvingPoint_mem (Nat.succ_lt_succ h_lt))

/-- For `tᵢ = t / 2 ^ i` the number `x'(tᵢ₊₁) = σ[tᵢ] / θ[tᵢ₊₁] ^ 4` is a unit, where
`x = translatedX`. -/
lemma norm_deriv_translatedX_halvingPoint (i : ℕ) :
    ‖ιₚ (deriv C.translatedX (C.halvingPoint (i + 1)))‖ = 1 := by
  have hθ : ‖ιₚ (C.torsionValue 1 C.θ (C.halvingPoint (i + 1)))‖ = 1 :=
    C.norm_torsionValue_theta_halvingPoint i
  have h_double : C.torsionValue 1 C.σ (C.halvingPoint i) =
      C.torsionValue 1 C.θ (C.halvingPoint (i + 1)) ^ 4 *
        deriv C.translatedX (C.halvingPoint (i + 1)) := by
    rw [← two_mul_halvingPoint_succ, torsionValue_two_mul]
    refine C.torsionValue_eq_mul_theta_pow ?_
    rw [C.sigma_two_mul_eq (C.add_t_notMem_of_norm_eq_one hθ), mul_comm]
  simpa [h_double, hθ] using C.norm_torsionValue_sigma_halvingPoint i

/-! ### Interpolation and the integrality principle -/

/-- A polynomial whose values at the nodes `translatedX (t / 2 ^ (i + 1))` are integral in `ℂ_p`
has integral coefficients. -/
lemma norm_coeff_le_one_of_norm_eval_halvingPoint_le_one {P : Polynomial ℂ}
    (hP : ∀ i : ℕ, ‖ιₚ (P.eval (C.translatedX (C.halvingPoint (i + 1))))‖ ≤ 1) (n : ℕ) :
    ‖ιₚ (P.coeff n)‖ ≤ 1 := by
  simpa using norm_coeff_le_one_of_norm_eval_le_one (P := P.map ιₚ)
    (fun i ↦ C.norm_translatedX_le_one (C.isTorsion_halvingPoint (i + 1))
      (C.norm_torsionValue_theta_halvingPoint i))
    (fun i j ↦ C.norm_translatedX_halvingPoint_sub) (by simpa using hP) n

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, with point `t` of order two, and let
`ιₚ : ℂ → ℂ_p` be a `p`-adic place. Suppose `f z = θ z ^ m (P₀(x z) + y z · P₁(x z))` whenever
`z + t ∉ Λ`, where `x = translatedX` is `℘(z + t) - ℘(t)` and `y = translatedY` is
`½(℘'(z + t) - a₁ x(z))`. Suppose also that `f` has integral torsion values in degree `m`, meaning
every torsion value `f[u]` has `‖ιₚ f[u]‖ ≤ 1`. Then every coefficient of `P₀` and `P₁` has image
under `ιₚ` of norm at most `1`. -/
lemma norm_coeff_le_one_of_hasIntegralValues {P₀ P₁ : Polynomial ℂ}
    (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
      (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z)))
    (h_int : C.HasIntegralValues m f) :
    (∀ n : ℕ, ‖ιₚ (P₀.coeff n)‖ ≤ 1) ∧ ∀ n : ℕ, ‖ιₚ (P₁.coeff n)‖ ≤ 1 := by
  -- Bound the values of `P₁` and then of `P₀` at the points `x(v i)`, and interpolate.
  -- Membership in `valRingCp p` is by definition having norm at most `1`.
  let v (i : ℕ) : ℂ := C.halvingPoint (i + 1)
  let F (u : ℂ) : ℂ := P₀.eval (C.translatedX u) + C.translatedY u * P₁.eval (C.translatedX u)
  have hθ (i : ℕ) : ‖ιₚ (C.torsionValue 1 C.θ (v i))‖ = 1 :=
    C.norm_torsionValue_theta_halvingPoint i
  have hv (i : ℕ) : C.IsTorsion (v i) := C.isTorsion_halvingPoint (i + 1)
  have hF {u : ℂ} (hu : C.IsTorsion u) (hθu : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) :
      ιₚ (F u) ∈ valRingCp p :=
    h_int.norm_le_one_of_eq_theta_pow_mul hu hθu (h_eq u (C.add_t_notMem_of_norm_eq_one hθu))
  have h₁ (i : ℕ) : ‖ιₚ (P₁.eval (C.translatedX (v i)))‖ ≤ 1 := by
    have h_diff : deriv C.translatedX (v i) * P₁.eval (C.translatedX (v i)) =
        F (v i) - F (-v i) := by
      simp only [F, ← translatedY_sub_translatedY_neg, translatedX_neg]
      ring
    have h_le : ‖ιₚ (deriv C.translatedX (v i) * P₁.eval (C.translatedX (v i)))‖ ≤ 1 := by
      rw [h_diff, map_sub]
      exact sub_mem (hF (hv i) (hθ i)) (hF (hv i).neg (by rw [torsionValue_theta_neg, hθ]))
    rwa [map_mul, norm_mul, norm_deriv_translatedX_halvingPoint, one_mul] at h_le
  have h₀ (i : ℕ) : ‖ιₚ (P₀.eval (C.translatedX (v i)))‖ ≤ 1 := by
    have h_sum : ιₚ (P₀.eval (C.translatedX (v i))) + ιₚ (C.translatedY (v i)) *
        ιₚ (P₁.eval (C.translatedX (v i))) ∈ valRingCp p := by
      simpa only [F, map_add, map_mul] using hF (hv i) (hθ i)
    exact (add_mem_cancel_right
      (mul_mem (C.norm_translatedY_le_one (hv i) (hθ i)) (h₁ i))).1 h_sum
  exact ⟨C.norm_coeff_le_one_of_norm_eval_halvingPoint_le_one h₀,
    C.norm_coeff_le_one_of_norm_eval_halvingPoint_le_one h₁⟩

/-- Let `d` be a prime `≡ 7 (mod 8)` and fix a `p`-adic place `ιₚ`. Let `f` be a section of degree
`m` (a theta function for `Λ` of degree `m`) with integral torsion values: for every torsion point
`u`, the value `f[u]` satisfies `‖ιₚ f[u]‖ ≤ 1`. Then `f` is a combination, with coefficients
integral in `ℂ_p`, of the monomials of the triples `(a, b, c)` with `c ≤ 1` and degree
`a + 2 b + 3 c = m` (the set `spanningExponents m`); off `t + Λ` these monomials are
`θ ^ m translatedX ^ b translatedY ^ c`. The scalars are the complex numbers whose image under `ιₚ`
lies in the valuation ring `valRingCp p`. -/
lemma mem_span_monomialSection {f : ℂ → ℂ} {m : ℕ} (hf : f ∈ C.sections m)
    (h_int : C.HasIntegralValues m f) :
    f ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' spanningExponents m) := by
  obtain ⟨P₀, P₁, h_deg₀, h_deg₁, h_eq⟩ := C.exists_eq_theta_pow_mul_eval hf
  obtain ⟨h_int₀, h_int₁⟩ := C.norm_coeff_le_one_of_hasIntegralValues h_eq h_int
  -- The summands `θ ^ m P₀(x)` and `θ ^ m y P₁(x)` extend to entire `g₀` and `g₁` in the span.
  obtain ⟨g₀, hg₀_mem, hg₀_diff, hg₀⟩ :=
    C.exists_mem_span_monomialSection_eq_theta_pow_mul_eval zero_le_one h_deg₀ h_int₀
  obtain ⟨g₁, hg₁_mem, hg₁_diff, hg₁⟩ :=
    C.exists_mem_span_monomialSection_eq_theta_pow_mul_eval le_rfl h_deg₁ h_int₁
  have h_off (z : ℂ) (hz : z + C.t ∉ C.Λ) : f z = (g₀ + g₁) z := by
    rw [Pi.add_apply, h_eq z hz, hg₀ z hz, hg₁ z hz]
    ring
  rw [C.eq_of_mem_sections_of_eq_off_translate hf (hg₀_diff.add hg₁_diff) h_off]
  exact add_mem hg₀_mem hg₁_mem

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, with point `t` of order two, and let `ιₚ` be
a `p`-adic place. Let `f` be an even section of degree `m` (a theta function for `Λ` with hermitian
form `m H` and multiplier `χ ^ m`) whose torsion values all have `ιₚ`-norm at most `1`. Then
`f = ∑ Rᵢ θ ^ (m - 2 i) σ ^ (2 i)` for a polynomial `R` with `ιₚ`-integral coefficients and degree
at most `m / 2`, and the Taylor series of `f` at `0` is that of `θ ^ m R(x)`, where
`x(z) = ℘(z + t) - ℘(t)` is `translatedX`; these are the clauses of `IsIntegralEvenExpansion`. -/
lemma exists_polynomial_of_even {f : ℂ → ℂ} {m : ℕ} (hf : f ∈ C.sections m)
    (h_int : C.HasIntegralValues m f) (hf_even : f.Even) :
    ∃ R : Polynomial ℂ, C.IsIntegralEvenExpansion m f R := by
  obtain ⟨R, h_deg, h_eq⟩ : ∃ R : Polynomial ℂ, (∀ i : ℕ, R.coeff i ≠ 0 → 2 * i ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m * R.eval (C.translatedX z) :=
    C.exists_eq_theta_pow_mul_eval_of_even hf hf_even
  -- This is the form `θ ^ m (P₀(x) + y P₁(x))` with `P₀ = R` and `P₁ = 0`.
  have hR_int : ∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1 :=
    (C.norm_coeff_le_one_of_hasIntegralValues (P₁ := 0) (by simpa using h_eq) h_int).left
  have h_natDegree : 2 * R.natDegree ≤ m := by
    rcases eq_or_ne R 0 with rfl | hR
    · simp
    · exact h_deg R.natDegree (Polynomial.leadingCoeff_ne_zero.2 hR)
  have h_off (z : ℂ) (hz : z + C.t ∉ C.Λ) : f z = ∑ i ∈ Finset.range (m / 2 + 1),
      R.coeff i * C.monomialSection (m - 2 * i, i, 0) z :=
    (h_eq z hz).trans (C.theta_pow_mul_eval_eq_sum_range h_natDegree hz)
  exact ⟨R, hR_int, h_natDegree,
    congrFun (C.eq_of_mem_sections_of_eq_off_translate hf (by fun_prop) h_off),
    C.taylorVia_eq_of_eq_theta_pow_mul_eval h_eq⟩

/-- Let `d` be a prime congruent to 7 mod 8. Let `f` be a section of degree `m` (a theta function
for `Λ` with hermitian form `m H` and multiplier `χ ^ m`) whose torsion values `f[u]` at all torsion
points `u` satisfy `‖ιₚ f[u]‖ ≤ 1`. Then the Taylor series of `f` at `0`, with `ιₚ` applied to its
coefficients, is the `m`-th power of that of the degree-one theta function `θ` times an element of
`integralSeriesRing`, the ring `𝒪[[y]]` of integral power series in the series of
`y(z) = ½(℘′(z + t) − a₁ x(z))` (`translatedY`), where `x(z) = ℘(z + t) − ℘(t)` and `t` is the
chosen point of order two. -/
lemma exists_taylorVia_eq_theta_pow_mul (hf : f ∈ C.sections m) (h_int : C.HasIntegralValues m f) :
    ∃ u ∈ C.integralSeriesRing, taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * u :=
  (C.exists_taylorVia_eq_theta_pow_mul_of_mem_span
    (fun ⟨_, _, _⟩ hx ↦ (mk_mem_spanningExponents.1 hx).right)
    (C.mem_span_monomialSection hf h_int)).right

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IsogenyIntegrality
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isogenies and translates act integrally on expansions

Let `p` be a prime and `ιₚ : ℂ →+* ℂ_[p]` a fixed embedding. For a lattice `Λ` of a `CMLattice`, the
function `y_Λ = translatedY` is the second Weierstrass coordinate at `z + t` in the model of the
lattice, `(℘′(z + t) - a₁ x(z)) / 2` with `x(z) = ℘(z + t) - ℘(t)`, `a₁` the `xy`-coefficient of
that Weierstrass model and `t` the chosen point of order two, and `translatedYThetaCube` is the
entire extension of `y θ³`, where `θ` is the theta function of degree one, normalised by `θ(0) = 1`.
The ring `integralSeriesRing` is `𝒪[[y_Λ]]`, the integral power series in the Taylor series of
`y_Λ`, and `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its
coefficients.

* `New.CMLattice.exists_rescale_theta_eq_theta_pow_mul`: an isogeny of degree `N` pulls `θ` back to
  `θ ^ N` times an integral series in `y`.
* `New.CMLattice.rescale_translatedY_mem_integralSeriesRing`: an isogeny pulls `y` back to an
  integral series in `y`.
* `New.CMLattice.norm_le_one_of_mapsTo_lattice`: the multiplier of an isogeny is integral at `p`.
* `New.CMLattice.exists_rescale_twistedTranslate_eq_theta_pow_mul`: the pull-back of a torsion
  translate of `θ`.

The pull-back statements rest on the integrality principle for sections with integral torsion
values, and the integrality of the multiplier follows from the pull-back of `y`.

## Relation to the literature

Known result: an isogeny of elliptic curves with good reduction acts on the formal groups by an
integral power series. Background: Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and
VII.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.ComplexConjugate

namespace New.CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Let multiplication by `a` be an isogeny of degree `N` from the lattice `Λ` of `C` to the lattice
`Λ'` of `C'`, and let `G` be a section of degree `n` for `C'` (a theta function of that degree)
with integral torsion values (their images under `ιₚ` have norm at most `1`). Then the series of
`G(a z)` (Taylor series at `0`, mapped to `ℂ_[p]` by `ιₚ`) is the `N n`-th power of that of
`θ_Λ = C.θ` times an element of `C.integralSeriesRing`, the ring of integral power series in the
series of `y_Λ = C.translatedY`. -/
lemma exists_rescale_eq_theta_pow_mul {C' : CMLattice d} {a : ℂ} {N n : ℕ} {G : ℂ → ℂ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (hG_mem : G ∈ C'.sections n)
    (hG_int : C'.HasIntegralValues (p := p) n G) :
    ∃ u ∈ C.integralSeriesRing, (taylorVia ιₚ G).rescale (ιₚ a) = (taylorVia ιₚ C.θ ^ N) ^ n *
      u := by
  -- The pull-back `G(a z)` is a section of degree `n N` with integral torsion values.
  have h_int : C.HasIntegralValues (p := p) (n * N) fun z : ℂ ↦ G (a * z) :=
    hG_int.comp_isogeny h_isog
  simpa only [taylorVia, taylorAtZero_comp_mul, rescale_map, pow_mul'] using
    C.exists_taylorVia_eq_theta_pow_mul (C.comp_mul_mem_sections h_isog hG_mem) h_int

/-- Let multiplication by `a` be an isogeny of degree `N` from the lattice `Λ` of `C` to the lattice
`Λ'` of `C'`, and let `θ` be the normalised theta function of degree one. Then the series of
`θ_Λ'(a z)` (Taylor series at `0`, mapped to `ℂ_[p]` by `ιₚ`) is the `N`-th power of that of `θ_Λ`
times an element of `C.integralSeriesRing`. That ring consists of the integral power series in the
series of `y_Λ = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁ x(z))`, `x(z) = ℘(z + t) − ℘(t)` and
`t` is the chosen point of order two. -/
lemma exists_rescale_theta_eq_theta_pow_mul {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) :
    ∃ v ∈ C.integralSeriesRing, (taylorVia ιₚ C'.θ).rescale (ιₚ a) = taylorVia ιₚ C.θ ^ N * v := by
  simpa only [pow_one] using
    C.exists_rescale_eq_theta_pow_mul h_isog C'.theta_mem C'.hasIntegralValues_theta

/-- Let multiplication by `a` be an isogeny of degree `N` from the lattice `Λ` of `C` to the lattice
`Λ'` of `C'`, and write `y = translatedY`, that is, `y(z) = ½(℘′(z + t) − a₁ x(z))` with
`x(z) = ℘(z + t) − ℘(t)` for the chosen point `t` of order two of each lattice. Then the series of
`y_Λ'(a z)` (Taylor series at `0`, mapped to `ℂ_[p]` by `ιₚ`) lies in `C.integralSeriesRing`, the
ring of integral power series in the series of `y_Λ`. -/
lemma rescale_translatedY_mem_integralSeriesRing {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) :
    (taylorVia ιₚ C'.translatedY).rescale (ιₚ a) ∈ C.integralSeriesRing := by
  -- The series of `θ_Λ'(a z)` is `θ_Λ ^ N R₁` and that of `(y θ³)_Λ'(a z)` is `θ_Λ ^ (3 N) R₃`,
  -- with `R₁`, `R₃` in `𝒪[[y_Λ]]` and `R₁(0) = 1`. So the series of `y_Λ'(a z)` is `R₃ / R₁ ^ 3`.
  have h_cube_mem : C'.translatedYThetaCube ∈ C'.sections 3 := by
    -- `translatedYThetaCube` is the monomial section with exponents `(0, 0, 1)`.
    simpa only [monomialSection, monomialDeg, pow_zero, pow_one, one_mul, zero_mul, zero_add] using
      C'.monomialSection_mem (0, 0, 1)
  obtain ⟨R₁, hR₁, hθ⟩ := C.exists_rescale_theta_eq_theta_pow_mul (p := p) h_isog
  obtain ⟨R₃, hR₃, h_cube⟩ : ∃ R₃ ∈ C.integralSeriesRing,
      (taylorVia ιₚ C'.translatedYThetaCube).rescale (ιₚ a) = (taylorVia ιₚ C.θ ^ N) ^ 3 * R₃ :=
    C.exists_rescale_eq_theta_pow_mul h_isog h_cube_mem C'.hasIntegralValues_translatedYThetaCube
  have h_factor : taylorVia ιₚ C'.translatedYThetaCube =
      taylorVia ιₚ C'.translatedY * taylorVia ιₚ C'.θ ^ 3 := by
    simp (disch := fun_prop) only [taylorVia, taylorAtZero_mul, taylorAtZero_pow, map_mul, map_pow,
      C'.taylorAtZero_congr fun _ hz ↦ C'.translatedYThetaCube_eq_translatedY_mul_theta_cube hz]
  -- Both theta series have constant term `1`, so `R₁` is a unit of `𝒪[[y]]`, with inverse `S`.
  have hθ_const (D : CMLattice d) : constantCoeff (taylorVia ιₚ D.θ) = 1 := by
    rw [constantCoeff_taylorVia, theta_zero, map_one]
  have h_const : constantCoeff R₁ = 1 := by
    simpa [constantCoeff_rescale, hθ_const] using (congrArg constantCoeff hθ).symm
  obtain ⟨S, hS, h_inv⟩ : ∃ S ∈ C.integralSeriesRing, R₁ * S = 1 :=
    C.isSeriesGenerator_translatedY.exists_mul_eq_one hR₁ (by rw [h_const, norm_one])
  have hθ_ne : (taylorVia ιₚ C.θ ^ N) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (pow_ne_zero N (ne_of_apply_ne constantCoeff (by simp)))
  have h_quot : (taylorVia ιₚ C'.translatedY).rescale (ιₚ a) * R₁ ^ 3 = R₃ := by
    rw [h_factor, map_mul, map_pow, hθ] at h_cube
    exact mul_left_cancel₀ hθ_ne (by linear_combination h_cube)
  have hy : (taylorVia ιₚ C'.translatedY).rescale (ιₚ a) = R₃ * S ^ 3 := by
    rw [← h_quot, mul_assoc, ← mul_pow, h_inv, one_pow, mul_one]
  rw [hy]
  exact mul_mem hR₃ (pow_mem hS 3)

/-- If multiplication by `a` maps the lattice `Λ` of `C` into the lattice `Λ'` of `C'`, then `a` is
integral at `p`: its image under the embedding `ιₚ : ℂ →+* ℂ_[p]` has norm at most `1`. This relies
on both lattices carrying the normalisation of `CMLattice`, namely `℘''(t) = 2` at the chosen point
`t` of order two, with `d` a prime congruent to 7 mod 8. -/
lemma norm_le_one_of_mapsTo_lattice {C' : CMLattice d} {a : ℂ} (h_maps : ∀ x ∈ C.Λ, a * x ∈ C'.Λ) :
    ‖ιₚ a‖ ≤ 1 := by
  -- The coefficient of `z` in the series of `y_Λ'(a z)`, which lies in `𝒪[[y_Λ]]`, is `ιₚ a`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.IsIsogeny C'.periodPair a N :=
    exists_isIsogeny_of_mul_mem_lattice h_maps
  have h_le : ‖coeff 1 ((taylorVia ιₚ C'.translatedY).rescale (ιₚ a))‖ ≤ 1 :=
    C.isSeriesGenerator_translatedY.norm_coeff_one_le_one
      (C.rescale_translatedY_mem_integralSeriesRing hN)
  rwa [coeff_rescale, C'.isSeriesGenerator_translatedY.coeff_one, pow_one, mul_one] at h_le

/-- Let `δ ≠ 0`, let multiplication by the conjugate `δ̄` be an isogeny of degree `N` of the
lattice `Λ` to itself, and let `δ v ∈ Λ`. Let `T_v θ = C.twistedTranslate 1 v C.θ`, the function
`z ↦ exp(-π (z v̄ + |v|²/2) / A) θ(z + v)` with `A` the area of `Λ`. Then the series of
`(T_v θ)(δ̄ z)` (Taylor series at `0`, mapped to `ℂ_[p]` by `ιₚ`) is the `N`-th power of that of
`θ` times an element of `C.integralSeriesRing`, the ring of integral power series in the series of
`y_Λ = C.translatedY`. -/
lemma exists_rescale_twistedTranslate_eq_theta_pow_mul {δ v : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C.periodPair (conj δ) N) (hδ₀ : δ ≠ 0) (hv : δ * v ∈ C.Λ) :
    ∃ R ∈ C.integralSeriesRing, (taylorVia ιₚ (C.twistedTranslate 1 v C.θ)).rescale (ιₚ (conj δ)) =
      taylorVia ιₚ C.θ ^ N * R := by
  -- The function is a section of degree `N = δ δ̄`. It is a pull-back of a translate of `θ` by a
  -- torsion point, so its torsion values are integral.
  have ⟨h_maps, h_degree⟩ : (∀ x ∈ C.periodPair.lattice, conj δ * x ∈ C.periodPair.lattice) ∧
      conj δ * conj (conj δ) * C.area = N * C.area := h_isog
  have hN : conj δ * δ = N := by
    have h_area : (C.area : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne'
    simpa only [Complex.conj_conj] using mul_right_cancel₀ h_area h_degree
  have h_torsion : C.IsTorsion v := by
    have hN₀ : N ≠ 0 := by
      rintro rfl
      simp [hδ₀] at hN
    refine ⟨N, hN₀, ?_⟩
    simpa only [← hN, mul_assoc] using h_maps (δ * v) hv
  have h_int : C.HasIntegralValues N fun z : ℂ ↦ C.twistedTranslate 1 v C.θ (conj δ * z) := by
    simpa only [one_mul] using (C.hasIntegralValues_theta.translate h_torsion).comp_isogeny h_isog
  -- The Taylor series of `z ↦ f (c z)` is that of `f` rescaled by `c`.
  simpa only [taylorVia, taylorAtZero_comp_mul, rescale_map] using
    C.exists_taylorVia_eq_theta_pow_mul (C.twistedTranslate_comp_mem h_isog hv) h_int

end New.CMLattice
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ChowlaSelberg
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Odd class number, ζ_K = ζ·L(s, χ), theta functions with CM and Chowla–Selberg

Throughout, `K = ℚ(√-d)` (`New.QuadField d`) for a prime `d ≡ 7 mod 8` (`New.PrimeSevenModEight d`),
and `χ` is the Legendre symbol modulo `d`. For such `K` the class number is odd, and the Dedekind
zeta function factors as `ζ_K(s) = ζ(s) L(s, χ)`. The second part treats curves with complex
multiplication by `K`, given by CM lattices `C : New.CMLattice d`. For these curves the file proves
a complex multiplication law for the translates of the theta function when the lattice is `Ω₀ 𝓞_K`,
and the formula of Chowla and Selberg for the areas of the conjugate lattices.

## Main definitions and results

* `New.QuadField.classGroup_sq_bijective`: squaring permutes the class group, that is, the class
  number is odd.
* `New.QuadField.eulerProd_one_eq_zeta_mul`: `ζ_K(s) = ζ(s) L(s, χ)` for real `s > 1`, with `χ` the
  Legendre symbol modulo `d`.
* `New.CMLattice.IsComplexMultiplicationData`, `New.CMLattice.complex_multiplication_theta`: the
  action of `σ` on the translates of `θ` by torsion points is given by one finite adele of `K`, if
  the lattice is `Ω₀ 𝓞_K`.
* `New.CMLattice.sum_kronecker_terms`: Kronecker's limit formula summed over the class group.
* `New.CMLattice.chowla_selberg`: after scaling by the conjugates of one unit, all conjugate
  lattices have the area that this sum gives.

Notions from other files:
* `New.CMLattice`: A lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`; the discriminant of `Λ` is `a₁⁴ - 64`.
* `New.CMLattice.θ`: The twisted translate of the sigma function by `t`, normalised to `1` at `0`.
* `PeriodPair.area`: The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods
  ω₁, ω₂ of a period pair.
* `New.chowlaSelbergConst`: The real number `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant.

## Relation to the literature

Known result: The class number of an imaginary quadratic field of prime discriminant is odd. Here it
is stated as bijectivity of squaring on the class group, for primes congruent to 7 modulo 8. Source:
C. F. Gauss, Disquisitiones; D. Cox, Primes of the form x²+ny² (1989), §3 and §6.

Known result: The Dedekind zeta function of a quadratic field is the product of the Riemann zeta
function and the L-function of its character, and the sum of the zeta functions of its ideal
classes. Source: J. Neukirch, Algebraic Number Theory (1999), VII.5 and VII.10.

Known result: The formula of Lerch and of Chowla and Selberg for the geometric mean of
area · |disc|^(1/6) over the ideal classes (`New.CMLattice.sum_kronecker_terms`). Here the
discriminant is prime with 2 split, and the mean is left in terms of the logarithmic derivative of
the L-function at 1, with no Gamma values. The integrality of isogenies then gives one number, a
unit at every p-adic place, whose conjugates scale all conjugate lattices to this area. Source: A.
Selberg, S. Chowla, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110; B. Gross,
On the periods of abelian varieties, arXiv 2005.04194.

Known result: The main theorem of complex multiplication for elliptic curves, without the
reciprocity law. It is shown that the conjugate lattice is `Ω 𝔠² / N(𝔠)` and that one finite adele
describes the Galois action on the translates of the theta function by torsion points. The adele is
not identified with the Artin map and is not shown here to be a unit. Source: G. Shimura,
Introduction to the Arithmetic Theory of Automorphic Functions (1971), Thm 5.4; J. Milne, Complex
Multiplication (2020), 9.17.
-/

/-!
## The odd class number and the factorisation of ζ_K

* `New.QuadField.eq_d_of_span_eq_sq`: only `d` ramifies in `K`. Both the oddness of the class number
  and the factorisation of `ζ_K` use this.

Convention: `New.eulerProd a s` is the Euler product `∏ (1 - a v * q_v ^ (-s))⁻¹` over the primes of
`K`.
-/

/-!
## Complex multiplication for theta functions and the Chowla–Selberg formula

A CM lattice `C : New.CMLattice d` is a lattice `Λ ⊂ ℂ` stable under `𝓞_K`, with a point of order
two and a number `a₁`. For `σ` an automorphism of `ℂ` over `K`, `New.CMLattice.galConjugate C σ` is
a CM lattice with the number `σ a₁`. `New.taylorVia σ f` is the Taylor series at `0` of `f` with `σ`
applied to its coefficients, and `C.twistedTranslate 1 y f` is
`z ↦ exp(-π (z ȳ + |y|²/2) / A) f(z + y)`, with `A` the area of `Λ`.
-/

namespace New

open _root_.Complex _root_.NumberField _root_.Real _root_.FractionalIdeal _root_.GRHReadable.Finset _root_.Finset _root_.Prod _root_.GRHReadable.New.QuadField _root_.ClassGroup _root_.IsAlgClosed _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {d : ℕ} [PrimeSevenModEight d]

/-- Let `f` be a family of pairs (number, ideal) over the class group such that each
`scaledIdeal d (f c)`, the module `u 𝔞` for `f c = (u, 𝔞)`, multiplies the lattice of `A c` into
that of `B c`, and the product of the ideals contains `1`. Then the product of the numbers is
`p`-adically integral, for the place `ιₚ : ℂ → ℂ_p`. -/
lemma CMLattice.norm_prod_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      scaledIdeal d (f c) * (A c).latticeModule ≤ (B c).latticeModule)
    (h_one : 1 ∈ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).2.val) :
    ‖ιₚ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).1‖ ≤ 1 := by
  -- the integral elements form an `𝓞_K`-algebra `O`; it contains each factor because a number
  -- that maps one CM lattice into another is integral (`norm_le_one_of_mapsTo_lattice`)
  let O : Subalgebra (𝓞 (QuadField d)) ℂ :=
    ⟨(valRingCp p).toSubsemiring.comap ιₚ, norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d))⟩
  have h_factor (c : ClassGroup (𝓞 (QuadField d))) : scaledIdeal d (f c) ≤ O.toSubmodule :=
    fun a ha ↦ norm_le_one_of_mapsTo_lattice (A c) (Submodule.mul_le.mp (hf c) a ha)
  have h_prod : scaledIdeal d (∏ c, f c) ≤ O.toSubmodule :=
    calc _ = ∏ c, scaledIdeal d (f c) := map_prod ..
      _ ≤ O.toSubmodule ^ classNumber (QuadField d) :=
          prod_le_pow_card univ _ _ fun c _ ↦ h_factor c
      _ = O.toSubmodule := O.isIdempotentElem_toSubmodule.pow_eq (classNumber_ne_zero _)
  exact h_prod (mem_scaledIdeal.mpr ⟨1, h_one, by simp⟩)

/-- Let `f c = (u c, 𝔞 c)` be a family over the class group such that the module
`scaledIdeal d (f c) = u c 𝔞 c` times the lattice of `A c` is the lattice of `B c`, and the product
of the ideals `𝔞 c` is `1`. Then the product of the absolute values of the `u c` at the `p`-adic
place `ιₚ : ℂ → ℂ_p` is `1`. -/
lemma CMLattice.prod_norm_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      (B c).latticeModule = scaledIdeal d (f c) * (A c).latticeModule)
    (h_prod : ∏ c : ClassGroup (𝓞 (QuadField d)), (f c).2 = 1) :
    ∏ c : ClassGroup (𝓞 (QuadField d)), ‖ιₚ (f c).1‖ = 1 := by
  -- both the product and its inverse are integral (`norm_prod_le_one`)
  have h_le : ∏ c, ‖ιₚ (f c).1‖ ≤ 1 := by
    simpa [fst_prod] using norm_prod_le_one (fun c ↦ (hf c).ge) (by simp [snd_prod, h_prod])
  have h_inv : (∏ c, ‖ιₚ (f c).1‖)⁻¹ ≤ 1 := by
    simpa [fst_prod] using
      norm_prod_le_one (fun c ↦ (scaledIdeal_inv_mul_le_iff (f c)).2 (hf c).le)
        (by simp [snd_prod, h_prod])
  exact h_le.antisymm ((inv_le_one₀ (prod_pos (by simp))).1 h_inv)

/-- The formula of Chowla and Selberg, with a unit: for a CM lattice `C` for `K = ℚ(√-d)` there is
a number `u`, a unit at every `p`-adic place `ιₚ : ℂ → ℂ_p`, such that for the automorphisms `σ` of
`ℂ` over `K` the lattices `σ(u) Λ^σ`, `Λ^σ` the lattice of `C.galConjugate σ`, all have the area
`π exp (γ - Re L'/L(1, χ_K)) 2π / √d`, where the exponent is `chowlaSelbergConst d`. -/
lemma CMLattice.chowla_selberg (C : CMLattice d) :
    ∃ u : ℂ,
      -- `u` has norm one at every `p`-adic place
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ = 1) ∧
      -- the area of every conjugate lattice
      ∀ σ : Gal(ℂ/QuadField d),
        (C.galConjugate σ).area * ‖σ u‖ ^ 2 = π * rexp (chowlaSelbergConst d) * (2 * π / √d) := by
  -- Take ideals `𝔠 𝒞`, one in each class, with product `(1)`, CM lattices `D 𝒞 = μ 𝒞 • 𝔠 𝒞 • Λ`,
  -- and a `12 h`-th root `u` of `∏ (μ 𝒞)¹² disc (D 𝒞)`, `h` the class number. Kronecker's limit
  -- formula, summed over the conjugates of the `D 𝒞`, gives the area.
  obtain ⟨𝔠, h_class : ∀ 𝒞, ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞, h_prod : ∏ 𝒞, 𝔠 𝒞 = 1⟩ :=
    exists_mk_eq_and_prod_eq_one (d := d)
  choose D μ hD using fun 𝒞 ↦ C.exists_latticeModule_eq_scaledIdeal_mul (𝔠 𝒞)
  have h_pos : 0 < 12 * classNumber (QuadField d) := by simp [classNumber_pos]
  obtain ⟨u, hu⟩ := exists_pow_nat_eq (∏ 𝒞, μ 𝒞 ^ 12 * ((D 𝒞).a₁ ^ 4 - 64) : ℂ) h_pos
  refine ⟨u, fun p _ _ ↦ ?_, fun σ ↦ ?_⟩
  · -- `∏ μ 𝒞` is a unit, and so are the discriminants (`norm_disc_eq_one`)
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one h_pos.ne', ← norm_pow, ← map_pow, hu]
    simp [prod_mul_distrib, prod_pow, map_ofNat, norm_disc_eq_one,
      prod_norm_eq_one (A := fun _ ↦ C) hD h_prod]
  -- the conjugates `E 𝒞` of the `D 𝒞` lie one in each class
  let E (𝒞 : ClassGroup (𝓞 (QuadField d))) : CMLattice d := (D 𝒞).galConjugate σ
  obtain ⟨x, hx⟩ := (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal
  have hE (𝒞 : ClassGroup (𝓞 (QuadField d))) :
      (E 𝒞).latticeModule = scaledIdeal d (((μ 𝒞).map σ, 𝔠 𝒞) * x) := by
    rw [latticeModule_galConjugate_eq_mul σ (hD 𝒞), hx, map_mul]
  have h_kronecker : ∑ 𝒞, (2 * eulerMascheroniConstant -
      Real.log ((E 𝒞).area / (2 / √d) / π ^ 2) - Real.log ‖(E 𝒞).a₁ ^ 4 - 64‖ / 6) =
        classNumber (QuadField d) * (2 * eulerMascheroniConstant - chowlaSelbergConst d) :=
    sum_kronecker_terms hE (by simp [h_class, ← eq_mul_inv_iff_mul_eq])
  -- the mean of `log (area · |disc|^(1/6))` over the `E 𝒞` is the logarithm of the left side `B`
  set B : ℝ := (C.galConjugate σ).area * ‖σ u‖ ^ 2
  have h_product : ∏ 𝒞, (E 𝒞).area * ‖(E 𝒞).a₁ ^ 4 - 64‖ ^ (6⁻¹ : ℝ) =
      B ^ classNumber (QuadField d) :=
    prod_area_mul_norm_disc_galConjugate σ hD h_prod hu
  have h_area (𝒞 : ClassGroup (𝓞 (QuadField d))) : (E 𝒞).area ≠ 0 := (area_pos _).ne'
  have h_disc (𝒞 : ClassGroup (𝓞 (QuadField d))) : 0 < ‖(E 𝒞).a₁ ^ 4 - 64‖ :=
    norm_pos_iff.2 (by simpa [← disc_eq] using weierstrass_disc_ne_zero _)
  have h_mean : ∑ 𝒞, (Real.log (E 𝒞).area + Real.log ‖(E 𝒞).a₁ ^ 4 - 64‖ / 6) =
      classNumber (QuadField d) * Real.log B := by
    rw [← Real.log_pow, ← h_product,
      log_prod fun 𝒞 _ ↦ mul_ne_zero (h_area 𝒞) (rpow_pos_of_pos (h_disc 𝒞) _).ne']
    simp [Real.log_mul, log_rpow, h_area, h_disc, (rpow_pos_of_pos (h_disc _) _).ne',
      div_eq_inv_mul]
  have hd_pos : 0 < d := NeZero.pos d
  have h_log : Real.log B = chowlaSelbergConst d + Real.log (2 / √d) + 2 * Real.log π := by
    have h_term (𝒞 : ClassGroup (𝓞 (QuadField d))) : Real.log ((E 𝒞).area / (2 / √d) / π ^ 2) =
        Real.log (E 𝒞).area - Real.log (2 / √d) - 2 * Real.log π := by
      simp [log_div, h_area, hd_pos.ne', pi_ne_zero]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (classNumber_ne_zero (QuadField d))) ?_
    rw [← h_mean]
    simp only [h_term, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      Finset.card_univ, classNumber] at h_kronecker ⊢
    linear_combination -h_kronecker
  have hB_pos : 0 < B := by
    refine mul_pos (area_pos _) (pow_pos (norm_pos_iff.2 ((map_ne_zero σ).2 ?_)) 2)
    rintro rfl
    simpa [h_pos.ne', prod_eq_zero_iff, ← disc_eq, ↓weierstrass_disc_ne_zero] using hu.symm
  rw [← Real.exp_log hB_pos, h_log]
  simp [field, Real.exp_add, two_mul, Real.exp_log, hd_pos, pi_pos, one_add_one_eq_two]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Cartan multiplication and norms of products

`New.WeylIndexFamily n κ` indexes the basis, and `New.weylEval n κ y` is the vector of values of the
basis at `y`. The tensor product `(p, q) ↦ a p * b q` is written `(vecMulVec b a).vec`, since
`Matrix.vec` swaps the two indices.
-/

section Cartan

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.SetLike

namespace New.GL

variable {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

variable (R n κ κ') in
/-- The matrix of multiplication: row `(p, q)` holds the integer coordinates of the product of the
basis elements `nablaBasis ℤ n κ p` and `nablaBasis ℤ n κ' q` in the basis for `κ + κ'`, cast to
`R`. -/
noncomputable def comulMatrix :
    Matrix (WeylIndexFamily n κ × WeylIndexFamily n κ') (WeylIndexFamily n (κ + κ')) R :=
  of fun (p, q) k ↦
    (Function.invFun (nablaCombination (κ + κ')) (nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q) k : ℤ)

/-- The multiplication matrix sends the evaluation vector at `y` for `κ + κ'` to the tensor product
of those for `κ` and `κ'`: the right side is `(p, q) ↦ weylEval n κ' y q * weylEval n κ y p`. -/
lemma comulMatrix_mulVec_weylEval (y : (Σ τ : Φ, n τ) × ℕ → R) :
    comulMatrix R n κ κ' *ᵥ weylEval n (κ + κ') y =
      (vecMulVec (weylEval n κ' y) (weylEval n κ y)).vec := by
  -- Expand the product of two basis elements in the basis for `κ + κ'` over `ℤ`, then map to `R`
  -- and evaluate at `y`.
  funext ⟨p, q⟩
  have h_mem : nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q ∈ nablaFamily ℤ n (κ + κ') := by
    rw [nablaFamily, diagramWeight_add]
    exact mul_mem_graded prod_tableauPoly_mem_nabla prod_tableauPoly_mem_nabla
  have h_expand : ∑ k : WeylIndexFamily n (κ + κ'), comulMatrix ℤ n κ κ' (p, q) k •
      nablaBasis ℤ n (κ + κ') k = nablaBasis ℤ n κ p * nablaBasis ℤ n κ' q :=
    sum_coords_nablaBasis h_mem
  simpa [comulMatrix, mulVec, dotProduct, weylEval, vecMulVec_apply, mul_comm] using
    congrArg (fun P ↦ (P.map (algebraMap ℤ R)).eval y) h_expand

variable [IsDomain R] [Infinite R]

/-- Over an infinite domain, the multiplication matrix `C` is equivariant: for the Schur matrices
`S` of a family `g` of square matrices, `(S κ g ⊗ S κ' g) C = C * S (κ + κ') g`. -/
lemma comulMatrix_equivariant (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ g ⊗ₖ schur κ' g * comulMatrix R n κ κ' =
      comulMatrix R n κ κ' * schur (κ + κ') g := by
  -- Test on the evaluation vectors, which `C` sends to tensor products
  -- (`comulMatrix_mulVec_weylEval`).
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  simp [comulMatrix_mulVec_weylEval, schur_mulVec_weylEval_of_schurDetExp_eq_zero,
    kronecker_mulVec_vec,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

end New.GL

end Cartan

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

section NeatLevel

open _root_.NumberField _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Rat _root_.RingHom _root_.Module _root_.Matrix.Module _root_.Algebra _root_.Ideal.Algebra

namespace New.Variety

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {x : GL n (𝔸f E)} {β : Matrix n n E} {𝔑 : 𝓞 E}

/-- A CM field that contains a primitive `5040`-th root of unity has degree at least `3` over `ℚ`,
hence at least two infinite places. -/
instance instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 [h : HasPrimitiveRoot5040 E] : Nontrivial (InfinitePlace E) := by
  -- A primitive root of unity of order `5040` makes the degree of `E` at least `3`, and the
  -- degree is twice the number of infinite places.
  obtain ⟨ζ, hζ⟩ := h.exists_primitive_root
  have h_deg : 3 ≤ Module.finrank ℚ E :=
    (show 3 ≤ Nat.totient 5040 * Nat.totient 1 by decide +kernel).trans
      (totient_mul_totient_le_finrank _ 1 rfl .one hζ)
  have h_finrank : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) :=
    finrank_eq_two_mul_card_infinitePlace E
  exact one_lt_card_iff_nontrivial.1 (by omega)

/-! ### Frames and their multipliers -/

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

/-! ### Uniqueness of the form, and automorphisms -/

variable {E : Type} [Field.{0} E] [NumberField E] {x : GL n (𝔸f E)} {y : GL n E} in
omit [Nonempty n] Ψ in
/-- If `x⁻¹ y x` is congruent to `1` modulo the ideal `J` of `Ô E`, and `J` meets `𝓞 E` inside the
ideal `I`, then the trace of `y - 1` is an algebraic integer `t` that lies in `I`. -/
lemma exists_eq_trace_sub_one_mem_of_mem_congruenceGL {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) :
    ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I := by
  obtain ⟨-, h_row⟩ := h_cong
  -- The trace is invariant under conjugation by `x`, and the diagonal entries lie in `J`.
  have h_conj : ((x⁻¹ * toFinGL y * x).val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J :=
    Submodule.sum_mem _ fun i _ ↦ h_row i i
  have h_mem : algebraMap E (𝔸f E) (y.val - 1).trace ∈
      Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J := by
    simpa [map_trace, trace_mul_cycle] using h_conj
  obtain ⟨⟨a, ha_int⟩, ha_mem, ⟨⟩⟩ := h_mem
  exact ⟨⟨(y.val - 1).trace, algebraMap_mem_Ô.1 ha_int⟩, rfl, hJI ha_mem⟩

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {x : GL n (𝔸f E)} {y : GL n E}
  {β : Matrix n n E}

omit Ψ in
/-- An algebraic integer `t` of `E` whose images under all the embeddings `Φ v` have modulus at
most `B` has norm at most `B ^ [E : ℚ]` in absolute value. -/
lemma abs_norm_le_pow_finrank_of_forall_norm_le {E : Type} [Field.{0} E] [CMType E]
    {t : 𝓞 E} {B : ℝ} (h_le : ∀ v : InfinitePlace E, ‖Φ v (t : E)‖ ≤ B) :
    |(Algebra.norm ℤ t : ℝ)| ≤ B ^ finrank ℚ E := by
  -- `|N t| = ∏ v, ‖Φ v t‖ ^ 2`, and `[E : ℚ]` is twice the number of places `v`.
  rw [← Rat.cast_intCast, Algebra.coe_norm_int, abs_norm_eq_prod_norm_sq]
  calc ∏ v : InfinitePlace E, ‖Φ v (t : E)‖ ^ 2
      ≤ ∏ _v : InfinitePlace E, B ^ 2 := by
        gcongr with v
        exact h_le v
    _ = B ^ finrank ℚ E := by
        simp [finrank_eq_two_mul_card_infinitePlace, pow_mul]

omit [Nonempty n] Ψ in
/-- Let `x⁻¹ y x` be congruent to `1` modulo the ideal `J` of `Ô E`, where `J` meets `𝓞 E` inside an
ideal `I` of norm above `(2 * card n) ^ [E : ℚ]`. If the images of the trace of `y - 1` under all
the embeddings `Φ v` have modulus at most `2 * card n`, then the trace of `y` is `card n`. -/
lemma trace_eq_card_of_mem_congruenceGL {E : Type} [Field.{0} E] [CMType E]
    {x : GL n (𝔸f E)} {y : GL n E} {I : Ideal (𝓞 E)} {J : Ideal (Ô E)}
    (h_cong : x⁻¹ * toFinGL y * x ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id)
    (hJI : under (𝓞 E) J ≤ I) (h_large : (2 * card n) ^ finrank ℚ E < absNorm I)
    (h_conj_le : ∀ v : InfinitePlace E, ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n) :
    y.val.trace = card n := by
  obtain ⟨t, ht_eq, ht_mem⟩ : ∃ t : 𝓞 E, (t : E) = (y.val - 1).trace ∧ t ∈ I :=
    exists_eq_trace_sub_one_mem_of_mem_congruenceGL h_cong hJI
  have h_norm_lt : |Algebra.norm ℤ t| < absNorm I := by
    rify at h_large ⊢
    rw [← ht_eq] at h_conj_le
    exact (abs_norm_le_pow_finrank_of_forall_norm_le h_conj_le).trans_lt h_large
  -- The norm of `t` is a multiple of `absNorm I` and smaller in absolute value, hence `0`.
  have h_zero : t = 0 := Algebra.norm_eq_zero_iff.1
    (Int.eq_zero_of_abs_lt_dvd (absNorm_dvd_norm_of_mem ht_mem) h_norm_lt)
  simpa [h_zero, sub_eq_zero] using ht_eq.symm

omit [Nonempty n] Ψ in
/-- Let `β` be positive definite at the infinite place `w`. If `y` preserves `β` (`yᴴ β y = β`) and
the trace of `y` is `card n`, then `y = 1`: the positive definite form `A ↦ tr (β⁻¹ Aᴴ β A)` at
`w` takes the value `n - n - n + n = 0` at `A = y - 1`. -/
lemma eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq {E : Type} [Field.{0} E] [CMType E]
    {y : GL n E} {β : Matrix n n E} (w : InfinitePlace E)
    (h_pos : (β.map (Φ w)).PosDef) (h_form : y.valᴴ * β * y.val = β)
    (h_trace : y.val.trace = card n) :
    y = 1 := by
  refine Units.ext (map_injective (Φ w).injective ?_)
  -- `vec_sub` is left out: it would split `vec (y - 1)` before the form is evaluated.
  simpa [kronecker_mulVec_vec, star_vec_dotProduct_vec, sub_mul, ← mul_assoc,
    ← map_conjTranspose_mul_mul, -vec_sub, h_pos.det_pos.ne', ← map_trace, h_form, h_trace,
    sub_eq_zero, trace_mul_cycle] using
    (h_pos.inv.transpose.kronecker h_pos).dotProduct_mulVec_pos (x := vec (y.map (Φ w) - 1))

end

/-! ### Neat levels and freeness -/

omit [Nonempty n] Ψ

/-- Freeness for the definite space `stdSpace E n`: let `E` be a CM field with at least two infinite
places, and let the `w i` be distinct finite places whose norms have product above
`(2 * card n) ^ [E : ℚ]`. Let `γ` be a rational unitary element and `g` lie in G_f. If the conjugate
`g⁻¹ γ g` (with γ embedded in G_f) lies in the integral level `stdLevel E n`, which is
G_f ∩ GL_n(Ô E) (hypothesis `hk`), and reduces to `1` modulo every `w i`, then `γ = 1`. -/
lemma eq_one_of_reduceAt_eq_one {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {γ : U (stdSpace E n).J} {g : Gf E n}
    (hk : g⁻¹ * (stdSpace E n).embFin γ * g ∈ stdLevel E n)
    (h_red : ∀ i : ι, stdLevel.reduceAt (w i) ⟨g⁻¹ * (stdSpace E n).embFin γ * g, hk⟩ = 1) :
    γ = 1 := by
  -- The number `tr (γ - 1) = tr (g⁻¹ γ g - 1)` lies in the product of the `w i`, and its conjugates
  -- have modulus at most `2 * card n`. Comparing norms shows that it is `0`, and then
  -- `tr (γ - 1)ᴴ (γ - 1) = 0`.
  let y : GL n E := γ
  have h_isom : y.valᴴ * (1 : Matrix n n E) * y.val = 1 := mem_U.1 γ.property
  have h_conj_le (v : InfinitePlace E) : ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by
    -- The image of `y` under `Φ v` is unitary, so its entries have modulus at most `1`.
    have h_unitary : y.val.map (Φ v) ∈ unitaryGroup n ℂ := by
      simpa [mem_unitaryGroup_iff', star_eq_conjTranspose,
        ← conjTranspose_map (Φ v) (map_star_complex (Φ v))] using
        congrArg (fun A : Matrix n n E ↦ A.map (Φ v)) h_isom
    have h_entry (i : n) : ‖Φ v (y.val i i) - 1‖ ≤ 1 + 1 :=
      norm_sub_le_of_le (entry_norm_bound_of_unitary h_unitary i i) norm_one.le
    calc ‖Φ v (y.val - 1).trace‖
      _ = ‖∑ i : n, (Φ v (y.val i i) - 1)‖ := by simp [Matrix.trace]
      _ ≤ ∑ _i : n, (1 + 1 : ℝ) := norm_sum_le_of_le _ fun i _ ↦ h_entry i
      _ = 2 * card n := by simp [two_mul]
  -- The kernel `J` of reduction at all the `w i` meets `𝓞 E` in the product of the `w i`.
  let J : Ideal (Ô E) := ⨅ i : ι, ker (reduceAt (w i))
  have h_cong : g.val⁻¹ * toFinGL y * g.val ∈
      congruenceGL (Submodule.map (Algebra.linearMap (Ô E) (𝔸f E)) J) id := by
    rw [← stdSpace_embFin γ]
    -- The entries of `g⁻¹ γ g - 1` reduce to `0` at every `w a`, so they lie in `J`.
    refine ⟨hk, fun i j ↦ ?_⟩
    let k : intGL n (Ô E) := ⟨(g⁻¹ * (stdSpace E n).embFin γ * g).val, hk⟩
    have h_entry_mem : intGL.toMatrix k i j - intGL.toMatrix (1 : intGL n (Ô E)) i j ∈ J :=
      mem_iInf.2 fun a ↦ intGL.map_eq_one.1 (h_red a) i j
    exact Submodule.mem_map_of_mem h_entry_mem
  have h_under : under (𝓞 E) J ≤ ∏ i : ι, (w i).asIdeal := by
    simp [J, SetLike.le_def, mem_prod_finPlace_iff hw]
  have h_trace : y.val.trace = card n :=
    trace_eq_card_of_mem_congruenceGL h_cong h_under (by rwa [map_prod]) h_conj_le
  obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h_pos : ((1 : Matrix n n E).map (Φ v)).PosDef := by simpa using PosDef.one
  exact Subtype.ext (eq_one_of_conjTranspose_mul_mul_eq_of_trace_eq v h_pos h_isom h_trace)

/-- Let `E` be a CM field with at least two infinite places. Let the `w i` be distinct finite places
whose norms have product above `(2 * card n) ^ [E : ℚ]`. Let `K` be a subgroup of the finite adelic
unitary group `Gf E n` whose elements are integral and reduce to `1` modulo every `w i`. Then for
`g` in `Gf E n`, the stabiliser of the coset `g K` is trivial. The stabiliser is taken in the
unitary group over `E` of the definite form `stdSpace E n` (identity matrix, sum of norms of
coordinates), embedded in `Gf E n`. A case of Minkowski's lemma on integral matrices of finite
order. -/
lemma classAut_eq_bot {E : Type} [Field.{0} E] [CMType E] {w : ι → FinPlace E}
    [Nontrivial (InfinitePlace E)] (hw : w.Injective)
    (h_large : (2 * card n) ^ finrank ℚ E < ∏ i : ι, (w i).q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut (stdSpace E n).Γf K g = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩
  obtain ⟨hk, h_red⟩ := mem_levelOf.1 (hK hγ)
  simp [eq_one_of_reduceAt_eq_one hw h_large hk fun a ↦ congrFun h_red a]

end New.Variety

end NeatLevel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steps E'/E of base change and commuting families of Hecke operators

This file sets up base change along an extension `E'/E` of prime degree. It records
place-by-place properties of base change `New.baseChangeGf` and of the Galois action
`New.galoisGf` on the finite adelic unitary group. It defines matching pairs of test functions at
the places above a set `S` of places. It relates operators on fixed vectors to functions on the
group through a common element of the group ring, and builds commuting families of local and
spherical Hecke operators.

## Main definitions and results

* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms: `μ (z z̄) = 1` exactly when `z` is a principal idele times a norm from `E'`.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.placesAbove E' S`: the places of `E'` above `S ∪ S̄`; `New.IsMatchingPairAbove`: matching
  pairs of functions (`New.IsMatchingPair`) at these places.
* `New.IsLocalRetraction`, `New.isLocalRetraction_ofSplitPlace`: a group `A` that is a retract of
  the finite adelic unitary group at a set `S` of places; GL_n of the completion at a split place is
  one.
* `New.exists_isHeckeFunctionRelation`: the Hecke operators of `A` and spherical operators away from
  `S` commute on the vectors fixed by the level, and their products are operators of functions.

Notions from other files:
* `New.adeleNorm`: for an extension `L/K` of number fields, the norm from the finite adeles of `L`
  to the finite adeles of `K`, as a multiplicative map.
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

/-!
## Steps, compatible CM types and matched places

* `New.CMTypeOver`: a CM type of the larger field that restricts to the given one.
* `New.kerCompNorm`: the ideles of `E'` whose norm is killed by `μ`.
-/

section StepDefs

open _root_.NumberField

namespace New

variable {E : Type}
  (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Algebra E E']
  (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

/-- A CM type of `L` that restricts to the given CM type of `K`: the embedding chosen at a place
extends the one chosen at the place below. -/
class CMTypeOver (K L : Type*) [Field K] [Field L] [Algebra K L]
    [PlaceEmbedding K] extends CMType L where
  /-- An embedding of `L` is the one chosen at its place exactly when its restriction to `K` is the
  embedding chosen at the place below. -/
  eq_chosen_iff (σ : L →+* ℂ) :
      σ = Φ (InfinitePlace.mk σ) ↔
        σ.comp (algebraMap K L) = New.Φ (InfinitePlace.comap (InfinitePlace.mk σ) (algebraMap K L))

end New

end StepDefs

namespace New

/-!
## Base change and Galois action place by place

* `New.atPlace_galoisGf`, `New.atPlace_baseChangeGf`: local components;
  `New.baseChangeGf_mem_stdLevel`, `New.baseChangeGf_mem_supportedOn`: base change respects
  integrality and supports.

`g.atPlace w` is the component at `w`; `New.Gf.supportedOn n S` consists of the elements trivial
outside `S ∪ S̄`, `New.Gf.trivialOn n S` of those trivial on `S`; `New.idem S` is the indicator
adele of `S`.
-/

section BaseChangePlaces

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Gf _root_.IsGalois

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'}
  (S : Set (FinPlace E)) (g : Gf E n)

/-! ### Places above `S` and local components -/

variable (E') in
/-- The set of finite places of `E'` lying above a place of `S` or above the complex conjugate of a
place of `S`. -/
def placesAbove : Set (FinPlace E') := FinPlace.below (L := E') E ⁻¹' S.conjClosure

variable {σ μ S g}

/-! ### Integrality and supports -/

@[simp]
lemma star_mem_placesAbove : star u ∈ placesAbove E' S ↔ u ∈ placesAbove E' S := by
  -- `star` exchanges the two parts of `S.conjClosure`.
  simp only [placesAbove, Set.mem_preimage, below_star, Set.conjClosure, Set.mem_union, star_star]
  exact or_comm

end BaseChangePlaces

/-!
## Operators on fixed vectors coming from one group ring element

Bookkeeping for the trace formula. For a representation `π` of `G` and a subgroup `K`,
`New.IsOperatorOf π K T f` says that the operator `T` on the `K`-fixed vectors and the function `f`
on `G` come from one element `a` of the group ring: `T` is the action of `a`, and `f` is read from
its image `New.Variety.cosetFn K a` in `ℂ[G ⧸ K]`.
-/

/-!
## Local retracts and commuting families of Hecke operators

* `New.exists_isHeckeFunctionRelation`: commuting local and spherical Hecke operators on the vectors
  fixed by the level, with the functions of their products.
* `New.exists_remaining_places`: the places not above `S ∪ S̄` are cut into those above `T ∪ T̄`,
  where the level is maximal, and the rest.
-/

section BaseChangeHeckeFamily

open _root_.LinearMap _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety

variable {E E' n W A : Type*} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W}
  {S T : Set (FinPlace E)} (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) [Group A] (a : A →* Gf E n)
  (r : Gf E n →* A)

section LocalOperators

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

/-- The Hecke operators of `φ` and `ψ` commute on the `L`-fixed vectors. -/
def HeckeCommute (L : Subgroup G) (φ ψ : G → ℂ) : Prop :=
  ∀ x ∈ levelSpace ρ L, heckeFun ρ L φ (heckeFun ρ L ψ x) = heckeFun ρ L ψ (heckeFun ρ L φ x)

@[simp]
lemma heckeCommute_self (L : Subgroup G) (φ : G → ℂ) : HeckeCommute ρ L φ φ :=
  fun _ _ ↦ rfl

end LocalOperators

end BaseChangeHeckeFamily

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.KillingPolynomials
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Free cocharacter weights force rank n and identify killing polynomials

A Galois representation that is only known to be killed, for most Frobenius elements (the filter
`New.mostFrobenii`), by monic polynomials of degree `n` is shown to have rank `n`, given that the
span of its image contains the diagonal matrices and that a one-parameter torus with `n` free
weights (`New.HasNoSmallRelations`) lies in the Zariski closure of a conjugate of the image of every
neighbourhood of `1`.

* `New.powMinor y m a`: a minor of order `m` of the matrix whose column `j < m` lists the entries of
  `y ^ j`. Over a field all of them vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
  dependent.
* `New.exists_factor_charpoly`: over an integrally closed domain, if these minors all vanish, a
  factor of degree less than `m` of the characteristic polynomial of `y` kills `y`.
* `New.HasNoSmallRelations.inv_scalar_on_blocks`: if these minors vanish, with `m ≤ n + 1` and `c`
  surjective, for `diagonal (T ∘ e ∘ c) * x` over the Laurent polynomials, then `n < m` and on each
  fibre of `c` the block of `x⁻¹` is a scalar matrix.
* `New.card_eq_and_charpoly_eq`: the rank is `n` and the polynomials are the characteristic
  polynomials.

Notions from other files:
* `New.Ω`: the field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is
  algebraically closed and is algebraic over `ℚ`.
* `New.HasNoSmallRelations e`: for `e : Fin n → ℤ`, distinct exponent vectors `α` of the same total
  degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`.
* `New.FrobeniusDatum E`: a place of degree one of `E` with a Frobenius element `frob` above it.
* `New.mostFrobenii E`: the filter of sets of such data that, inside every nonempty open set of
  `Gal(Ω/E)`, contain all data at almost all places whose Frobenius lies in a smaller nonempty open
  set.
* `T i`: the monomial of degree `i` in the Laurent polynomials `k[T;T⁻¹]`.

## Relation to the literature

Known result: Rank n and characteristic polynomials from Frobenius polynomial relations. Let a
continuous representation have image spanning the diagonal matrices, and let monic degree-n
polynomials kill it at most Frobenius elements. If a cocharacter with free (very different)
exponents constrains it, then its rank is n and the polynomials are its characteristic polynomials
at most Frobenius elements. This is one step inside the known construction of Galois representations
for definite unitary groups. In the literature, Frobenius polynomial relations on a dense set
determine a representation when the n-dimensional one is known and large. Related work:
Boston–Lenstra–Ribet 1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018;
Fayad–Nekovář 2019; Harris–Taylor 2001, VII.1.8.

See also `Lib.GaloisRep.Main.OddRank`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Algebra _root_.Fintype _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.ConjAct _root_.LaurentPolynomial _root_.Fin _root_.Matrix.Fin _root_.Filter

variable {k K N R S A : Type} [NormedField k] [Fintype N] [DecidableEq N] [CommRing R] [CommRing S]
  {m n : ℕ} {e : Fin n → ℤ}
  (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R] [Algebra A S]

@[simp]
lemma map_powMinor (a : Fin m → N × N) (φ : R →ₐ[A] S) :
    φ (powMinor y m a) = powMinor (φ.mapMatrix y) m a := by
  have h_pow (j : ℕ) : y.map φ ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor, powMinor, φ.map_det]
  congr 1
  ext i j
  simp [h_pow, flip, uncurry]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `g(0) = 0`, then `log (exp g) = g`, where `exp g` is `expSubst g`. -/
lemma logOf_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    logOf (expSubst g) = g := by
  have h_one : constantCoeff (expSubst g) = 1 := constantCoeff_expSubst hg_zero
  have h_ne : (expSubst g : ℂ_[p]⟦X⟧) ≠ 0 := fun h ↦ by simp [h] at h_one
  -- The constant terms agree, and so do the derivatives after multiplication by `exp g`.
  refine derivative.ext (mul_left_cancel₀ h_ne ?_) (by rw [constantCoeff_logOf h_one, hg_zero])
  rw [mul_derivative_logOf h_one, derivative_expSubst hg_zero]

/-- If `f(0) = 1`, then `exp (log f) = f`, where `exp` is `expSubst` and `log f` is `logOf f`. -/
lemma expSubst_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) : expSubst (logOf f) = f := by
  have h_log : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  have h_neg : constantCoeff (-logOf f) = 0 := by simp [h_log]
  -- Both sides are inverse to `exp (-log f)`: the product with `f` has derivative zero.
  have h_mul : expSubst (-logOf f) * f = 1 := by
    refine derivative.ext ?_ (by simp [constantCoeff_expSubst h_neg, hf])
    rw [Derivation.leibniz, derivative_expSubst h_neg, map_neg, derivative_one, smul_eq_mul,
      smul_eq_mul, ← mul_derivative_logOf hf]
    ring
  have h_expSubst : expSubst (logOf f) * expSubst (-logOf f) = 1 := by
    simp [← expSubst_add _ h_log h_neg, expSubst.eq_1 0, subst_zero_eq_C_constantCoeff]
  exact left_inv_eq_right_inv h_expSubst h_mul

namespace IsSeriesGenerator

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), let `f` be a series with integral coefficients (an element of the range of
`seriesToCp`) and `h ∈ B` without constant term. Then `f(h) ∈ B`. -/
lemma subst_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧} (hB : IsSeriesGenerator B T)
    {f h : ℂ_[p]⟦X⟧} (hf : f ∈ seriesToCp.range) (hh : h ∈ B) (hh_zero : constantCoeff h = 0) :
    f.subst h ∈ B := by
  -- With `Z` inverse to `T`, a series lies in `B` if and only if its value at `Z` is integral.
  obtain ⟨Z, hZ_zero, -, -, h_mem⟩ : ∃ Z : ℂ_[p]⟦X⟧, constantCoeff Z = 0 ∧ T.subst Z = X ∧
      Z.subst T = X ∧ ∀ {u : ℂ_[p]⟦X⟧}, u ∈ B ↔ u.subst Z ∈ seriesToCp.range :=
    hB.exists_subst_inverse
  have hZh_zero : constantCoeff (h.subst Z) = 0 := (constantCoeff_subst_eq hZ_zero).trans hh_zero
  have hZh_int (k : ℕ) : ‖coeff k (h.subst Z)‖ ≤ 1 := mem_range_seriesToCp.1 (h_mem.1 hh) k
  have hf_int (j : ℕ) : ‖coeff j f‖ * 1 ^ j ≤ 1 := by simpa using mem_range_seriesToCp.1 hf j
  rw [h_mem, subst_comp_subst_apply (.of_constantCoeff_zero' hh_zero)
    (.of_constantCoeff_zero' hZ_zero), mem_range_seriesToCp]
  exact fun n ↦ norm_coeff_subst_le_of_lt hZh_zero zero_le_one (fun k _ ↦ hZh_int k) hf_int
    n.lt_succ_self

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`), `c ≠ 0`, `v(c) ≥ 1 / (p - 1)`, that is,
`‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `exp (c g) = 1 + c H` with `H ∈ B`, where `exp` is
`expSubst`, then `g ∈ B`. -/
lemma mem_of_expSubst_smul_eq {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {c : ℂ_[p]} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {g H : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (hH : H ∈ B) (h_exp : expSubst (c • g) = 1 + c • H) : g ∈ B := by
  -- Taking logarithms gives `g = (log (1 + c X) / c)(H)`, an integral series in `H`.
  have hcg : constantCoeff (c • g) = 0 := by simp [hg_zero]
  have hH_zero : constantCoeff H = 0 := by simpa [h_exp, hc_ne] using constantCoeff_expSubst hcg
  have hs : HasSubst H := .of_constantCoeff_zero' hH_zero
  have h_log : (c⁻¹ • rescale c (log ℂ_[p])).subst H = g :=
    calc _ = c⁻¹ • logOf (1 + c • H) := by
          rw [subst_smul hs, subst_rescale_eq_subst_smul _ hs, logOf_eq, add_sub_cancel_left]
      _ = g := by rw [← h_exp, logOf_expSubst hcg, inv_smul_smul₀ hc_ne]
  rw [← h_log]
  exact hB.subst_mem (inv_smul_rescale_log_mem hc) hH hH_zero

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), `m` prime to `p` and `g(0) = 0`. If `(exp g) ^ m ∈ B`, where `exp g` is
`expSubst g`, then `exp g ∈ B`. -/
lemma expSubst_mem_of_pow_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {m : ℕ} (hm : p.Coprime m) {g : ℂ_[p]⟦X⟧}
    (hg_zero : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ B) : expSubst g ∈ B := by
  -- If `b(0) = 1` and `b ^ m = 1 + X`, then `exp g` is `b` at `(exp g) ^ m - 1`.
  obtain ⟨b, hb_mem, hb_one, hb_pow⟩ := exists_pow_eq_one_add_X hm
  have hm_ne : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  set u : ℂ_[p]⟦X⟧ := expSubst g ^ m - 1 with hu
  have hu_zero : constantCoeff u = 0 := by simp [hu, constantCoeff_expSubst hg_zero]
  have hs : HasSubst u := .of_constantCoeff_zero' hu_zero
  have h_root : b.subst u = expSubst g := by
    refine eq_of_pow_eq_pow_of_constantCoeff_eq_one hm_ne
      ((constantCoeff_subst_eq hu_zero).trans hb_one)
      (constantCoeff_expSubst hg_zero) ?_
    rw [← subst_pow hs, hb_pow, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X, hu]
    ring
  rw [← h_root]
  exact hB.subst_mem hb_mem (sub_mem h_pow (one_mem B)) hu_zero

end IsSeriesGenerator

end New

end SeriesBounds
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.MatrixNormBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auerbach's lemma, ultrametric matrix bounds and Gram norms

This file collects norm estimates for linear maps and matrices.

## Main definitions and results

* `New.exists_auerbach`: linear forms indexed by a compact space that vanish together only at `0`,
  with images in a normed field depending continuously on the index, contain the coordinate forms
  of a basis on whose vectors all forms of the family take values of image norm at most `1`. These
  forms are chosen to maximise the norm of the image of their determinant; Cramer's rule gives the
  bound.
* `New.norm_mulVec_le_of_nonneg`, `New.norm_mulVec_le`: over an ultrametric field, a matrix whose
  entries have norm at most `c ≥ 0` multiplies the sup norm of a vector by at most `c`, whatever its
  size.
* `New.sqrt_weylNormSq_le_of_dual`: a bound on the Gram norm of Weyl modules by duality.
* `New.sqrt_weylNormSq_sum_le`: the triangle inequality for the Gram norm of Weyl modules.

## Relation to the literature

Known result: Auerbach's lemma, here for a compact family of linear forms.
-/

/-! ## Auerbach's lemma for a compact family of linear forms -/

/-! ## Sup norm bound for matrix–vector products over ultrametric fields -/

/-- Over an ultrametric normed field, a matrix whose entries have norm at most `c ≥ 0` multiplies
the sup norm of a vector by at most `c`, whatever the size of the matrix. -/
lemma New.norm_mulVec_le_of_nonneg {K l m : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype l] [Fintype m] {M : Matrix l m K} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  -- In an ultrametric field a sum is bounded by its largest term.
  rw [M.mulVec_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc)

/-!
## Duality for Gram norms

For an automorphism `σ` of `ℂ`, we bound the values at `σ ∘ v` of the Gram norm
`ξ ↦ √(weylNormSq ξ)`, where `New.weylNormSq ξ` is the real part of `ξ* G ξ` for the integer Gram
matrix `G`. The coordinates are indexed by `New.WeylIndex n κ`: families, one for each `τ : T`, of
basis tableaux with entries indexed by `n` and column multiplicities `κ τ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

section TeichmullerLimits

open _root_.NumberField _root_.Complex _root_.IsLocalRing _root_.PadicInt _root_.GRHReadable.New.QuadField _root_.GRHReadable.AddChar _root_.AddChar _root_.ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

/-- The residue field of the valuation ring of `ℂ_[p]` has characteristic `p`, since `‖p‖ < 1`. -/
instance instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp : CharP (ResidueField (valRingCp p)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 (residue_eq_iff_valuation_sub_lt_one.2 ?_)
  change ‖(p : valRingCp p).val - 0‖₊ < 1
  simpa [← NNReal.coe_lt_coe] using norm_p_lt_one

/-- If `‖u - 1‖ < 1` in `ℂ_p` and `p ∣ q`, then `u ^ q ^ n` tends to `1` as `n → ∞`. -/
lemma tendsto_pow_pow_of_norm_sub_one_lt {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) {q : ℕ} (hq : p ∣ q) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ q ^ n) Filter.atTop (nhds 1) := by
  -- `k ↦ u ^ k` extends to a continuous character `κ` of `ℤ_p`, the one attached to `u - 1`,
  -- and `q ^ n → 0` in `ℤ_p`. The correspondence needs a bounded action of `ℤ_p` on `ℂ_p`.
  let alg : Algebra ℤ_[p] ℂ_[p] := .compHom _ Coe.ringHom
  let _ : SMul ℤ_[p] ℂ_[p] := alg.toSMul
  have : IsBoundedSMul ℤ_[p] ℂ_[p] :=
    ⟨fun a ↦ dist_smul_pair a.val, fun a b ↦ dist_pair_smul a.val b.val⟩
  let κ : {κ : AddChar ℤ_[p] ℂ_[p] // Continuous κ} :=
    (continuousAddCharEquiv_of_norm_mul p ℂ_[p]).symm ⟨u - 1, hu⟩
  have hκ (k : ℕ) : κ.val k = u ^ k := by simpa [κ] using κ.val.map_nsmul_eq_pow k 1
  -- by continuity, `κ (q ^ n) → κ 0 = 1`, as `q ^ n → 0`
  simpa [Function.comp_def, ← hκ] using (κ.prop.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_lt_one_iff.mpr hq))

/-- If `x` and `y` in the valuation ring of `ℂ_p` have the same residue, `‖y‖ = 1`, `p ∣ q` and
`y ^ q ^ n = y` for all `n`, then `x ^ q ^ n` tends to `y`. -/
lemma tendsto_pow_pow_of_residue_eq {q : ℕ} (hq : p ∣ q) {x y : valRingCp p}
    (hxy : residue (valRingCp p) x = residue (valRingCp p) y) (hy : ‖y.val‖ = 1)
    (hy_fixed : ∀ n : ℕ, y.val ^ q ^ n = y.val) :
    Filter.Tendsto (fun n : ℕ ↦ x.val ^ q ^ n) Filter.atTop (nhds y.val) := by
  have hy_ne : y.val ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq hy.symm)
  have h_sub : ‖x.val - y.val‖ < 1 := residue_eq_iff_valuation_sub_lt_one.1 hxy
  have h_div : ‖x.val / y.val - 1‖ < 1 := by simpa [div_sub_one hy_ne, hy] using h_sub
  simpa [div_pow, hy_fixed, hy_ne] using
    (tendsto_pow_pow_of_norm_sub_one_lt h_div hq).mul_const y.val

variable (d : ℕ) [PrimeSevenModEight d]

lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

/-- Let `p` be a prime, `d` a prime congruent to 7 modulo 8, and let `φ` map the integers of
`K = ℚ(√-d)` to a field of characteristic `p`. An element `z` with `z ^ q_p = z`, where
`q_p = primeNorm d p` is `p ^ 2` if the Legendre symbol `chiK d p = (p/d)` is `-1` and `p`
otherwise, is the image of an integer whose conjugate has the image `z ^ p`. -/
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) (z : k) (hz_pow : z ^ primeNorm d p = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = z ^ p := by
  -- The fixed points of Frobenius lie in the prime field, so they are images of integers.
  have prime_field (x : k) (hx : frobenius k p x = x) : ∃ n : ℤ, n = x :=
    (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 hx)
  rw [← frobenius_def]
  obtain h_not_inert | h_inert := em' (chiK d p = -1)
  · -- `q_p = p`: Frobenius fixes `z`, so a rational integer will do.
    obtain ⟨n, rfl⟩ := prime_field z (by simpa [h_not_inert, frobenius_def] using hz_pow)
    exact ⟨n, by simp⟩
  -- `q_p = p²`: Frobenius applied twice fixes `z`, and it acts as conjugation on `e = φ betaK`,
  -- where `betaK = (1 + √-d) / 2`. We write `z = m + n e` with `m`, `n` fixed by Frobenius and take
  -- `a = m + n betaK`.
  have hp_ne_two : p ≠ 2 := fun h_two ↦ by simp [h_two, chiK_two] at h_inert
  have hz : frobenius k p (frobenius k p z) = z := by
    simpa [h_inert, frobenius_def, sq, pow_mul] using hz_pow
  have he : frobenius k p (φ (betaK d)) = 1 - φ (betaK d) := by
    rw [frobenius_def, ← pow_one p, eq_comm, eq_map_betaK_pow_iff hp_ne_two, h_inert,
      show φ (sqrtNegDInt d) = 2 * φ (betaK d) - 1 by simp [map_ofNat]]
    ring
  -- `2 e - 1`, a square root of `-d`, has the `(p - 1)`-st power `-1`, so it is not `0`.
  have hδ_ne : 2 * φ (betaK d) - 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_inert, h_zero, map_ofNat, Nat.sub_ne_zero_of_lt hp.out.one_lt]
      using chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ)
  -- Frobenius negates both `z - z ^ p` and `2 e - 1`, so it fixes their quotient `n`.
  have hδ_frob : frobenius k p (2 * φ (betaK d) - 1) = -(2 * φ (betaK d) - 1) := by
    rw [map_sub, map_mul, map_one, he, map_ofNat]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (z - frobenius k p z) / (2 * φ (betaK d) - 1) :=
    prime_field _ (by rw [map_div₀, map_sub, hz, hδ_frob, div_neg, ← neg_div, neg_sub])
  rw [eq_div_iff hδ_ne] at hn
  -- Frobenius sends `z - n e` to `z ^ p - n (1 - e)`, and `z - z ^ p = n (2 e - 1)`.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = z - n * φ (betaK d) := prime_field _ <| by
    rw [map_sub, map_mul, map_intCast, he]
    linear_combination hn
  -- Frobenius sends `z` to `z - n (2 e - 1)`, which is `m + n (1 - e)`, the image of `star a`.
  have h_frob_z : frobenius k p z = m + n * (1 - φ (betaK d)) := by linear_combination hn - hm
  exact ⟨m + n * betaK d, by simp [hm], by simp [h_frob_z, star_add, star_mul']⟩

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
def normPairClosure : Set (ℂ_[p] × ℂ_[p]) := closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- If `ζ` is an element of `ℂ_p` of norm `1` with `ζ ^ q_p = ζ`, where `q_p = primeNorm d p`
(`p ^ 2` if `chiK d p = -1`, else `p`), then `(ζ, ζ ^ (p + 1))` lies in `normPairClosure d`: it is a
limit of images under `ιₚ` of pairs `(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_norm : ‖ζ‖ = 1)
    (hζ_pow : ζ ^ primeNorm d p = ζ) : (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  -- Lift the residue of `ζ` to an integer `a` of `K` whose conjugate lifts that of `ζ ^ p`.
  -- With `q = q_p`, the powers `a ^ q ^ n` tend to `ζ` and their conjugates to `ζ ^ p`.
  let φ : 𝓞 (QuadField d) →+* valRingCp p :=
    ((ιₚ.domRestrict (QuadField d)).comp (algebraMap _ _)).codRestrict (valRingCp p)
      (norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d)))
  let z : valRingCp p := ⟨ζ, hζ_norm.le⟩
  obtain ⟨a, ha, ha_star⟩ : ∃ a : 𝓞 (QuadField d),
      residue (valRingCp p) (φ a) = residue (valRingCp p) z ∧
      residue (valRingCp p) (φ (star a)) = residue (valRingCp p) z ^ p :=
    exists_map_eq_and_map_star_eq_pow d ((residue (valRingCp p)).comp φ) _
      (by rw [← map_pow]; exact congrArg _ (Subtype.ext hζ_pow))
  set q : ℕ := primeNorm d p
  have hq : p ∣ q := by simp [q, apply_ite]
  have hζ_fixed (n : ℕ) : ζ ^ q ^ n = ζ := by
    simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ q) hζ_pow n
  have lim_a : Filter.Tendsto (fun n : ℕ ↦ (φ a).val ^ q ^ n) Filter.atTop (nhds ζ) :=
    tendsto_pow_pow_of_residue_eq hq ha hζ_norm hζ_fixed
  have lim_star : Filter.Tendsto (fun n : ℕ ↦ (φ (star a)).val ^ q ^ n) .atTop (nhds (ζ ^ p)) :=
    tendsto_pow_pow_of_residue_eq (y := z ^ p) hq ha_star (by simp [z, hζ_norm])
      (by simp [z, pow_right_comm _ p, hζ_fixed])
  -- The approximating integers are `b n = a ^ q ^ n`.
  let b : ℕ → ℂ := fun n ↦ ((a ^ q ^ n : 𝓞 (QuadField d)) : QuadField d)
  refine mem_closure_iff_seq_limit.2
    ⟨fun n ↦ (ιₚ (b n), ιₚ (b n * conj (b n))), fun n ↦ ⟨b n, ⟨a ^ q ^ n, rfl⟩, rfl⟩, ?_⟩
  simpa [b, φ, RingHom.codRestrict, pow_succ'] using lim_a.prodMk_nhds (lim_a.mul lim_star)

end TeichmullerLimits

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.SchwartzBruhat
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schwartz–Bruhat functions on a set of places and the Schrödinger model there

Functions on finite adelic vectors that only see the components at a set `S` of finite places, and
the action of the Heisenberg group on them when `S` is disjoint from its conjugate.

* `New.IsSchwartzBruhat S Ψ`: `Ψ` is Schwartz–Bruhat above `S`. Examples are the indicator
  `New.boxIndicator` of the vectors integral on `S` and the coset functions `New.cosetIndicator`.
* `New.IsSchwartzBruhat.eq_sum_cosetIndicator`, `New.IsSchwartzBruhat.mem_of_cosets`: such a
  function is a finite linear combination of coset functions.
* `New.schrodingerAct`: the Schrödinger model, with the Heisenberg law
  `New.schrodingerAct_schrodingerAct`. `New.semichar_smul_schrodingerAct` gives its form in the
  normalisation that represents the lattice, and its vacuum is the box function
  (`New.schrodingerAct_boxIndicator`).
* `New.Space.mem_range_schrodingerCombination`: every Schwartz–Bruhat function above `S` is a finite
  combination of Heisenberg translates of the box function.

Notions from other files:
* `New.idem S`: the finite adele with component 1 at the places of `S` and 0 elsewhere, so that
  `idem S • x` is the part of `x` at `S`.
* `New.stdLattice.selfDualAddChar`: a character of the finite adeles for which `Ô^n` is its own dual
  under the pairing `selfDualAddChar E (y* x)`.
* `Set.conjClosure`: the set `S ∪ S̄` of the places in `S` and their complex conjugates;
  `Set.IsConjDisjoint S` says that `S` and `S̄` are disjoint.
* `New.stdLattice.half` is `1 / 2`, `New.stdLattice.traceOneAdele` an integer `c₀` with
  `c₀ + c̄₀ = 1`, and `New.stdLattice.semichar x` is `selfDualAddChar E (c₀ / 2 * x* x)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.QuotientAddGroup _root_.OpenAddSubgroup _root_.Quotient _root_.QuotientAddGroup.Quotient _root_.GRHReadable.New.stdLattice _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Prod

attribute [local grind] IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E)) (g : Gf E n) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

/-! ### The Schrödinger model -/

variable {S}

variable [WeilData E]

namespace IsSchwartzBruhat

/-! ### Translates of the box function span -/

/-- Let `E` be a CM number field with Weil data (instances `CMType E`, `WeilData E`; they fix the
character in `schrodingerAct`), `n` a finite index type and `S` a set of finite places of `E`
disjoint from its complex conjugate. Let `Φ` be a function on finite adelic `n`-vectors that is
Schwartz–Bruhat above `S`: locally constant, depending only on the components at `S`, and with
compact support there. Then `Φ` is a finite combination of Heisenberg translates of the box
function: there are finitely supported coefficients `c` with
`Φ = ∑ c y • schrodingerAct S y (boxIndicator n S)`, which is `schrodingerCombination S c`. Here
`boxIndicator n S` is the indicator of the vectors integral at every place of `S`. -/
lemma _root_.GRHReadable.New.Space.mem_range_schrodingerCombination {S : Set (FinPlace E)}
    (hS : S.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ} (hΦ : IsSchwartzBruhat S Φ) :
    ∃ c : (n → 𝔸f E) →₀ ℂ, schrodingerCombination S c = Φ := by
  classical
  -- It suffices to treat a coset function. By Fourier inversion on the finite group
  -- `stdLattice / (B ∩ stdLattice)`, with `B` equal to `star t` times the lattice, the coset
  -- function is a multiple of a sum over the classes `q`. Each term is the box function, twisted by
  -- the character of `q` and moved to `z`.
  suffices h_coset : ∀ (t : (𝔸f E)ˣ) (z : n → 𝔸f E), t.val ∈ Ô E →
      cosetIndicator S t z ∈ (schrodingerCombination S).range by
    exact hΦ.mem_of_cosets (schrodingerCombination S).range fun _ _ ↦
      ⟨Set.univ, univ_mem, fun t z ht _ ↦ h_coset t z ht⟩
  intro t z ht
  let B : OpenAddSubgroup (n → 𝔸f E) :=
    comap (smulAddHom (𝔸f E) (n → 𝔸f E) (star t⁻¹.val)) (continuous_const_smul _)
      ⟨stdLattice E n, isOpen_stdLattice⟩
  have h_fintype : Fintype (stdLattice E n ⧸ B.toAddSubgroup.addSubgroupOf (stdLattice E n)) :=
    fintypeOfIndexNeZero (isCompact_stdLattice.relIndex_ne_zero_add B.isOpen)
  let f (q : stdLattice E n ⧸ B.toAddSubgroup.addSubgroupOf (stdLattice E n)) : (n → 𝔸f E) → ℂ :=
    schrodingerAct S (idem S • -z)
      (schrodingerAct S (star (idem S) • -(star t⁻¹.val • (q.out : n → 𝔸f E))) (boxIndicator n S))
  suffices h_eq : cosetIndicator S t z =
      ((latticeMeasure E n).real (B ∩ stdLattice E n) : ℂ) • ∑ q, f q by
    -- By the Heisenberg law each `f q` is a multiple of a translate of the box function.
    have h_translate (y : n → 𝔸f E) :
        schrodingerAct S y (boxIndicator n S) ∈ (schrodingerCombination S).range :=
      ⟨Finsupp.single y 1, by simp⟩
    rw [h_eq]
    refine smul_mem _ _ (sum_mem fun q _ ↦ ?_)
    simp only [f, schrodingerAct_schrodingerAct hS]
    exact smul_mem _ _ (h_translate _)
  -- Evaluate at `x + z`; the two operators in `f q` are a translation and a character.
  funext w
  obtain ⟨x, rfl⟩ : ∃ x : n → 𝔸f E, x + z = w := ⟨w - z, sub_add_cancel w z⟩
  have h_term (q : stdLattice E n ⧸ B.toAddSubgroup.addSubgroupOf (stdLattice E n)) :
      f q (x + z) = selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ (q.out : n → 𝔸f E)) *
        boxIndicator n S x := by
    have h_arg (u : n → 𝔸f E) : star (-(star t⁻¹.val • u)) ⬝ᵥ idem S • x =
        star (-(star (idem S • t⁻¹.val • x) ⬝ᵥ u)) := by
      rw [Matrix.star_dotProduct]
      simp [mul_left_comm]
    simp only [f]
    rw [schrodingerAct_idem hS, schrodingerAct_star_idem_smul hS]
    simp only [add_neg_cancel_right, h_arg, selfDualAddChar_star, neg_neg]
  by_cases hx : x ∈ integralBox n S
  · -- Compute the integral of the character of `t⁻¹ • x` over the lattice in two ways: as a sum
    -- over the cosets of `B`, on which it is constant, and as `1` or `0` by self-duality.
    have h_const : ∀ y₁ y₂ : stdLattice E n, -(y₁ : n → 𝔸f E) + y₂ ∈ B →
        selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ (y₂ : n → 𝔸f E)) =
          selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ (y₁ : n → 𝔸f E)) := by
      -- Two points of one coset differ by a vector pairing integrally with `idem S • t⁻¹ • x`.
      intro y₁ y₂ h_diff
      have h_int : star (idem S • x) ⬝ᵥ star t⁻¹.val • (-(y₁ : n → 𝔸f E) + y₂) ∈ Ô E :=
        star_dotProduct_mem h_diff hx
      have h_split : star (idem S • t⁻¹.val • x) ⬝ᵥ (y₂ : n → 𝔸f E) =
          star (idem S • t⁻¹.val • x) ⬝ᵥ (y₁ : n → 𝔸f E) +
            star (idem S • x) ⬝ᵥ star t⁻¹.val • (-(y₁ : n → 𝔸f E) + y₂) := by
        simp only [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, dotProduct_neg,
          smul_eq_mul]
        ring
      rw [h_split, map_add_eq_mul, selfDualAddChar_eq_one_of_mem h_int, mul_one]
    have h_integral_eq_sum : ∫ y in (stdLattice E n : Set (n → 𝔸f E)),
          selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ y) ∂latticeMeasure E n =
        (latticeMeasure E n).real (B ∩ stdLattice E n) •
          ∑ᶠ q : stdLattice E n ⧸ B.toAddSubgroup.addSubgroupOf (stdLattice E n),
            selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ (q.out : n → 𝔸f E)) :=
      setIntegral_eq_finsum (ν := latticeMeasure E n) isCompact_stdLattice B.isOpen
        (F := fun y ↦ selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ y)) h_const
    rw [integral_selfDualAddChar_stdLattice, finsum_eq_sum_of_fintype] at h_integral_eq_sum
    have h_lhs : cosetIndicator S t z (x + z) =
        if idem S • t⁻¹.val • x ∈ stdLattice E n then 1 else 0 := by
      simp [cosetIndicator, integralBox]
    have h_box : boxIndicator n S x = 1 := by simp [hx]
    simp only [h_lhs, h_integral_eq_sum, Pi.smul_apply, Finset.sum_apply, h_term, h_box, mul_one,
      Complex.real_smul, smul_eq_mul]
  · -- Off the box both sides vanish, because `t` is integral.
    have h_not : t⁻¹.val • x ∉ integralBox n S := by
      refine fun h_mem ↦ hx ?_
      have h_t : t.val • idem S • t⁻¹.val • x ∈ stdLattice E n := smul_mem_stdLattice ht h_mem
      rwa [smul_smul, smul_smul, mul_right_comm, Units.mul_inv, one_mul] at h_t
    simp [cosetIndicator, h_term, hx, h_not]

end IsSchwartzBruhat

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vacuum projections and the finite part of the Weil representation

This file studies the projection P^S = `New.Space.projOn` S on the vectors that are vacua above a
set S of finite places. It shows that P^S is a self-adjoint projection and relates it to the
Heisenberg operators and to the Weil representation. It defines the finite part
`New.Space.finitePart` and shows that this subspace is stable under ϱ_f, under the projections and
under the finite unitary group. It also shows that the translates of the vacuum by representatives
modulo Ô^n form an orthonormal spanning family of the finite part.

The Weil representation ω of the adelic unitary group acts on 𝒮(V) = `New.𝒮`, together with the
Heisenberg operators ϱ(y) = `New.Space.ϱ` y. The operators of finite vectors,
ϱ_f = `New.Space.finHeisenbergOp`, are normalised to represent Ô^n = `New.stdLattice`:
ϱ_f(y) = `semichar` y • ϱ(`finVec` y), where finVec y has real part 0 and finite part αy (α the
finite idele of the Weil data) and `semichar` y is a root of unity, and vac = `New.Space.vacElem` is
the vacuum; ψ₀ = `selfDualAddChar E` is a character of 𝔸f E trivial on Ô, `half` is ½, and
`traceOneAdele` t satisfies t + t̄ = 1. For a set S of finite places of E, P^S = `New.Space.projOn`
S is the mean of ϱ_f(`idem` T • y) over y ∈ Ô^n, where `idem` T is the finite adele equal to 1 above
T and 0 elsewhere, for T = S ∪ S̄ = `Set.conjClosure` S; it projects onto the vectors that are vacua
above S. The finite part `New.Space.finitePart` is the span of the ϱ_f-translates of vac.

## Main definitions and results

* `New.Space.omega_projOn`, `New.Space.projOn_omega`: ω(g) commutes with P^S if g is integral on S;
  P^S ω(g) is a scalar on the image of P^S if g is supported above S.
* The finite part is stable under ϱ_f, under the projections `New.Space.projOn` and under the finite
  unitary group (`New.Space.omega_mem_finitePart`). The real vacuum projection `New.Space.projReal`
  fixes it.
* `New.Space.dataInner_finHeisenbergOp_rep_vacElem`, `New.Space.span_finHeisenbergOp_rep_vacElem`:
  the translates of vac by representatives of the classes modulo Ô^n are orthonormal and span the
  finite part.
* `New.Space.exists_eq_smul_omega_vacElem`: a vector of the finite part fixed by the lattice `g Ô^n`
  is a multiple of `ω(g) vacElem`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` and `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

namespace New.Space

/-!
## Projections on vacua above a set of places and at infinity

* `New.Space.projOn_projOn`, `New.Space.dataInner_projOn`, `New.Space.projOn_val`: P^S is a
  self-adjoint projection and multiplies values by an indicator function.

`New.Space.integrated` v f = v ⊗ f = ∫ v(y) ϱ(y) f over real vectors y, for v in Fock space. In the
statements, `v` is a vector of this Fock space. So is `w`, except where it is bound as a finite
place of E (as in `∀ w ∈ S`).
-/

/-!
## The finite part of the Weil representation

* `New.Space.isLocallyConstant_rho_finVec`, `New.Space.eventually_omega_eq_self`: vectors of the
  finite part are smooth for the finite Heisenberg group and for the finite unitary group.

A point of the unitary group is a pair (infinite, finite), so `V.ω (1, g)` is the action of a finite
point `g`.
-/

section FinitePart

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.stdLattice _root_.IsLocallyConstant _root_.Filter

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {f : 𝒮 V} (x : n → 𝔸f E)

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- Vectors of the finite part are smooth: for f in 𝒮_f, ω(1,k)f = f for all k in a
neighbourhood of 1 in the finite adelic unitary group. -/
lemma eventually_omega_eq_self (hf : f ∈ V.finitePart) :
    ∀ᶠ k : Gf E n in nhds 1, V.ω (1, k) f = f := by
  induction hf using span_induction with
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    rw [map_add, hk₁, hk₂]
  | smul c f₁ _ h₁ =>
    filter_upwards [h₁] with k hk₁
    rw [map_smul, hk₁]
  | mem _ h_gen =>
    obtain ⟨z, rfl⟩ := h_gen
    -- Near `1`, `k` lies in `stdLevel`, so it fixes the vacuum, and by local constancy `k z` acts
    -- on the vacuum as `z` does. As `k` is unitary, `semichar (k z) = semichar z`.
    have h_const :
        IsLocallyConstant fun k : Gf E n ↦ V.ϱ (finVec ((k : Matrix n n (𝔸f E)) *ᵥ z)) V.vacElem :=
      (isLocallyConstant_rho_finVec V.vacElem_mem_finitePart).comp_continuous (by fun_prop)
    filter_upwards [h_const.eventually_eq 1, isOpen_stdLevel.mem_nhds (by simp)] with k hk_z hk_mem
    have h_supp : k ∈ Gf.supportedOn n (⊤ : Set (FinPlace E)) := by simp
    have h_vac : V.ω (1, k) V.vacElem = V.vacElem :=
      V.omega_eq_self_of_mem_stdLevel h_supp V.projOn_vacElem hk_mem
    rw [omega_finHeisenbergOp, h_vac]
    simp [finHeisenbergOp, semichar, star_mulVec_dotProduct_mulVec, hk_z]

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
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

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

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

/-- Names are transported by a change of coordinates `D`. Let `S` and `S'` be disjoint from their
conjugates. Let the finite part `D.finEquiv` carry parts at `S'` to parts at `S`, and parts at
`S'.conjClosure` to parts at `S.conjClosure` (the sets with their conjugates). For `Ψ`
Schwartz–Bruhat above `S`, `D.map` sends the vector named by `Ψ` on the vacuum of `V₁` to the vector
named by `σ ∘ Ψ ∘ D.finEquiv`, at `S'`, on the vacuum of `V`. -/
lemma CoordChange.map_schrodingerOp {σ : ℂ →+* ℂ} [RingHomIsometric σ] (D : CoordChange E σ s₁ s)
    {S' : Set (FinPlace E)}
    (h_finEquiv_idem : ∀ x : n → 𝔸f E, D.finEquiv (idem S' • x) = idem S • D.finEquiv x)
    (h_finEquiv_idem_conj : ∀ x : n → 𝔸f E,
      D.finEquiv (idem S'.conjClosure • x) = idem S.conjClosure • D.finEquiv x)
    (hS : S.IsConjDisjoint) (hS' : S'.IsConjDisjoint) [hΨ : IsSchwartzBruhat S Ψ] :
    D.map (V₁.schrodingerOp S Ψ V₁.vacElem) =
      V.schrodingerOp S' (fun x : n → 𝔸f E ↦ σ (Ψ (D.finEquiv x))) V.vacElem := by
  classical
  -- Write `Ψ` as a finite combination of translates of the box function.
  obtain ⟨c, rfl⟩ := mem_range_schrodingerCombination hS hΨ
  -- The transported function is the combination, with coefficients `σ a`, of the translates by
  -- `D.finEquiv.symm y`.
  have h_comb : (fun x ↦ σ (schrodingerCombination S c (D.finEquiv x))) =
      c.sum fun y a ↦ σ a • schrodingerAct S' (D.finEquiv.symm y) (boxIndicator n S') := by
    simp [schrodingerAct, integralBox, ↓← D.selfDualAddChar_finEquiv, h_finEquiv_idem, apply_ite,
      ← D.finEquiv_mem, Finsupp.sum, funext_iff]
  have h_ϱ (x : n → 𝔸 E) : D.map (V₁.ϱ (D.φ x) V₁.vacElem) = V.ϱ x V.vacElem := by
    rw [D.map_rho, D.map_vacElem]
  -- On the vacuum, a translate names `ϱ` of the part of the translation vector above the places
  -- and their conjugates, and `D.map` intertwines `ϱ`.
  rw [h_comb]
  simp [hS, hS', h_finEquiv_idem_conj, apply_finVec, ← h_ϱ, Finsupp.sum,
    schrodingerOp_schrodingerAct_boxIndicator]

end New

/-! ## The Weil action on names and names over disjoint sets of places -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.RealTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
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

variable {f}

/-- An element f of 𝒮(V) whose values f(y) = θ(ϱ(y)f) vanish at all adelic vectors y with finite
part zero is zero. -/
lemma eq_zero_of_apply_realVec_eq_zero
    (h_vanish : ∀ y : NumberField.InfinitePlace E × n → ℂ, f (realVec y) = 0) :
    f = 0 := by
  -- By strong approximation the vectors `y` with rational finite part are dense, so it suffices
  -- to show that `f` vanishes at `V.x⁻¹ • y` for these. Translating by a rational vector changes
  -- `f` by a factor only, and removes the finite part.
  let emb : (n → (NumberField.InfinitePlace E → ℂ) × E) → n → 𝔸 E :=
    Pi.map fun _ ↦ Prod.map id (algebraMap E (𝔸f E))
  have h_dense : DenseRange emb :=
    .piMap fun _ ↦ denseRange_id.prodMap denseRange_algebraMap_finAdele
  have h_real (y : n → 𝔸 E) (hy : ∀ i, (y i).2 = 0) : f y = 0 := by
    rw [← realVec_realCoord_add y]
    simp [hy, ← Prod.zero_eq_mk, ← Pi.zero_def, h_vanish]
  -- At `V.x⁻¹ • emb a`, adding the vector of the rational `-(a i).2` removes the finite part.
  have h_on_range (a : n → (NumberField.InfinitePlace E → ℂ) × E) : f (V.x⁻¹ • emb a) = 0 := by
    have h_finite (i : n) : ((V.vecAtPoint (-snd ∘ a) + V.x⁻¹ • emb a) i).2 = 0 := by
      simp [vecAtPoint, Units.smul_def, emb, mulVec_eq_sum, snd_sum]
    rw [← V.apply_vecAtPoint_add f (-snd ∘ a), h_real _ h_finite]
    simp
  have h_translate (z : n → 𝔸 E) : f (V.x⁻¹ • z) = 0 :=
    h_dense.eq (f := fun z ↦ f (V.x⁻¹ • z)) (g := fun _ ↦ 0) h_on_range (x := z)
  refine V.data_ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := MulAction.surjective V.x⁻¹ x
  simpa using h_translate z

end EntireTheta

end New.Space

/-!
## The real vacuum in a mixed Schrödinger model

A splitting `D` (`New.Space.Splitting`) writes `V` as `l Eᵖ ⊕ ι V₀ ⊕ k Eᵖ` with `l`, `k` isotropic
and dual. Only the infinite places are treated. The last three results concern an element `g` of
`G E s` adapted to some `t` in `GL_p(𝔸)` (`New.Space.Splitting.IsAdapted`): the matrix
`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at the infinite places and integral finite entries.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.WeilData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil data of the CM field E = K(ζ) and the number s₀

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`;
`star` is complex conjugation on `E`. The infinite places `v` of `E` form a group isomorphic to
`Gal(E/K)` and to `(ℤ/q₁)ˣ`, and `v • w` is the pullback of a finite place `w` along the
automorphism `P.galOfPlace s v`. This file describes the places of `E` above a prime
`p ≡ 1` mod `q₁ d` and builds the Weil data of `E`. From the idele α of these data it defines the
number s₀ = `New.Parameters.vacuumRoot`, a root of `(chiFin α)⁻¹`, and computes the absolute
values of its conjugates over `K`.

## Main definitions and results

* `New.Parameters.q_eq_of_modEq_one`, `New.Parameters.nonempty_infinitePlace_equiv_finPlace`: for
  `p ≡ 1` mod `q₁ d` the places above `p` have norm `p`. If `a ∈ 𝓞 E` has `a ā = p c` with `c : ℕ`
  prime to `p`, those that divide `a` are in bijection with the infinite places.
* `New.Parameters.α`: the idele with component 1/P'(ζ) at the places that divide
  `New.Parameters.betaKInE` and 1 elsewhere.
* `New.Parameters.instWeilDataE`: the Weil data, with ȷ = −1/√−d.
* `New.Parameters.norm_gal_vacuumRoot`: for every automorphism `σ` of `ℂ` over `K`, ‖σ s₀‖ ^ 2 is
  the root discriminant of `E` divided by `√d`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`; `New.Parameters.q₁` is `3 ^ c * 2 ^ s * q₀`, with `c = ⌊log₃ s⌋ + 5`.
* `New.Parameters.Φ`: `P.Φ s` is the group of infinite places of `E`. It is distinct from the bare
  `Φ` of the CM type of `E` (`New.CMType`): `Φ v : E →+* ℂ` is the embedding over `K` inducing `v`.
* `New.WeilData`: an imaginary element ȷ, a finite idele α and a splitting character υ.
* `New.chiFin`: the character x ↦ υ(x)|x|^(−1/2) of the finite ideles of `E`, x being extended by
  1 at infinity.
* `New.Parameters.relDifferentGen`: P'(ζ), the value at `ζ` of the derivative of the cyclotomic
  polynomial of order `q₁`; it generates the different of `E/K`.
-/

noncomputable section

namespace New.Parameters

/-!
## Places above a prime congruent to `1` modulo `q₁ d`

Such a prime `p` has trivial Frobenius element.
-/

section SplitPrimes

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime]

/-- Let `p ≡ 1` modulo `q₁ d` be prime and `w` a place of `E` above `p`. An infinite place `v`, read
as an element of `Gal(E/K)`, fixes `w` if and only if it is the identity. -/
lemma smul_eq_self_iff_eq_one {v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w = w ↔ v = 1 := by
  rw [smul_eq_self_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod),
    frobElem_eq_one hp_mod]
  simp

/-- If `p ≡ 1` modulo `q₁ d` is prime, every finite place `w` of `E` above `p` has absolute norm
`w.q = p`. -/
lemma q_eq_of_modEq_one {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) : w.q = p := by
  rw [q_eq_pow_orderOf_frobElem hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod),
    frobElem_eq_one hp_mod, orderOf_one,
    pow_one]

/-- Let `E = P.E s`, the field generated over `K` by a primitive `P.q₁ s`-th root of unity. Let `w`
be a finite place of `E` above a prime `p ≡ 1` modulo `P.q₁ s * P.d`. Let `a` in `𝓞 E` satisfy
`a * star a = p * c`, with `c` a natural number prime to `p`. Then `w` contains exactly one of `a`
and `star a`. -/
lemma star_mem_iff_notMem {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    star a ∈ w.asIdeal ↔ a ∉ w.asIdeal := by
  have norm_mem : a * star a ∈ w.asIdeal := by simpa [h_norm] using mul_mem_right _ _ hp_mem
  refine ⟨fun h_star h_mem ↦ ?_, (w.isPrime.mem_or_mem norm_mem).resolve_left⟩
  -- if both `a` and `star a` lie in `w`, then `p * c` and hence `p` lie in `w ^ 2`
  have h_sq : (p * c : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
    simpa [← h_norm, sq] using mul_mem_mul h_mem h_star
  rcases w.isPrime.mem_pow_mul _ h_sq with hp_sq | hc_mem
  · exact natCast_notMem_sq hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod) hp_sq
  · exact w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem hc_mem

/-- Let `E = P.E s`, the field generated over `K` by a primitive `P.q₁ s`-th root of unity. Let `w`
be a finite place of `E` above a prime `p ≡ 1` modulo `P.q₁ s * P.d`. Let `u` and `v` be infinite
places in `P.Φ s`, read as elements of `Gal(E/K)`. If `v • w` is `u • w` or its conjugate
`star (u • w)`, then `u = v`. -/
lemma eq_of_smul_eq_or_smul_eq_star {u v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (huv : v • w = u • w ∨ v • w = star (u • w)) : u = v := by
  -- `u⁻¹ * v` sends `u • w` to `v • w`; it cannot conjugate `u • w`, and fixes it only if trivial
  have hp_mem_smul : (p : 𝓞 (P.E s)) ∈ (u • w).asIdeal :=
    mem_asIdeal_smul_iff.2 (by simpa using hp_mem)
  have inv_mul_smul_smul : (u⁻¹ * v) • u • w = v • w := by
    simp [HeightOneSpectrum.ext_iff, Ideal.ext_iff, galOfPlaceInt, smul_smul]
  rw [← inv_mul_smul_smul, smul_eq_self_iff_eq_one hp_mod hp_mem_smul, inv_mul_eq_one] at huv
  exact huv.resolve_right (smul_ne_star hp_mod hp_mem_smul)

/-- Let `E = P.E s`, and let `p ≡ 1` modulo `P.q₁ s * P.d` be prime. Let `a` in `𝓞 E` satisfy
`a * star a = p * c`, where `star` is complex conjugation and `c` is a natural number prime to `p`.
Then the infinite places of `E` (the type `P.Φ s`) are in bijection with the finite places above `p`
that contain `a`. -/
lemma nonempty_infinitePlace_equiv_finPlace (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) {a : 𝓞 (P.E s)}
    {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    Nonempty
      (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal}) := by
  classical
  -- Fix `w` above `p` and send `v` to the one of `v • w`, `star (v • w)` that contains `a`.
  obtain ⟨w, hw⟩ : ∃ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal :=
    FinPlace.exists_natCast_mem (P.E s) p
  have p_mem (v : P.Φ s) : (p : 𝓞 (P.E s)) ∈ (v • w).asIdeal :=
    mem_asIdeal_smul_iff.2 (by simpa using hw)
  have star_iff (v : P.Φ s) : a ∈ (star (v • w)).asIdeal ↔ a ∉ (v • w).asIdeal := by
    rw [mem_star_place, star_mem_iff_notMem hp_mod (p_mem v) h_norm h_coprime]
  let place (v : P.Φ s) : FinPlace (P.E s) := if a ∈ (v • w).asIdeal then v • w else star (v • w)
  have place_cases (v : P.Φ s) : place v = v • w ∨ place v = star (v • w) := ite_eq_or_eq _ _ _
  have place_mem (v : P.Φ s) : a ∈ (place v).asIdeal ∧ (p : 𝓞 (P.E s)) ∈ (place v).asIdeal := by
    by_cases ha_mem : a ∈ (v • w).asIdeal
    · rw [show place v = v • w from ite_eq_left ha_mem]
      exact ⟨ha_mem, p_mem v⟩
    · rw [show place v = star (v • w) from ite_eq_right ha_mem, star_iff, mem_star_place,
        star_natCast]
      exact ⟨ha_mem, p_mem v⟩
  refine ⟨.ofBijective (fun v ↦ ⟨place v, place_mem v⟩) ⟨fun u v huv ↦ ?_, fun w' ↦ ?_⟩⟩
  · -- `place u = place v` makes `v • w` equal to `u • w` or to its conjugate
    have place_eq : place u = place v := congrArg Subtype.val huv
    have h_or : v • w = u • w ∨ v • w = star (u • w) := by
      rcases place_cases u with hu | hu
      · rcases place_cases v with hv | hv
        · exact .inl (by rw [← hu, place_eq, hv])
        · exact .inr (by rw [← hu, place_eq, hv, star_star])
      · rcases place_cases v with hv | hv
        · exact .inr (by rw [← hu, place_eq, hv])
        · exact .inl (star_injective (by rw [← hu, place_eq, hv]))
    exact eq_of_smul_eq_or_smul_eq_star hp_mod hw h_or
  · -- `w'` is `v • w` or its conjugate for some `v`, and `a` lies in just one of the two
    obtain ⟨w', ha_mem, hp_mem⟩ := w'
    obtain ⟨v, rfl | rfl⟩ : ∃ v : P.Φ s, v • w = w' ∨ star (v • w) = w' :=
      exists_smul_eq_or_star hw hp_mem
    · exact ⟨v, Subtype.ext (ite_eq_left ha_mem)⟩
    · exact ⟨v, Subtype.ext (ite_eq_right ((star_iff v).1 ha_mem))⟩

end SplitPrimes

end New.Parameters

/-!
## The idele α and the Weil data of E

* `New.Parameters.v_alpha_mul_star_mul_relDifferentGen`: α·ᾱ·P'(ζ) is a unit at every finite place.
-/

section WeilDataOfE

open _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.Polynomial _root_.IsDedekindDomain.HeightOneSpectrum _root_.NeZero _root_.GRHReadable.Nat _root_.Nat

namespace New

/-- The multiplicative map `E → 𝔸f E` that puts `x` at the places of `S` and `1` at the other
places. With `e` the idempotent of `S` it is `x ↦ e x + (1 - e)`. -/
noncomputable def diagonalAtPlaces {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) :
    E →* 𝔸f E where
  toFun x := idem S * algebraMap E (𝔸f E) x + (1 - idem S)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    linear_combination
      -(algebraMap E (𝔸f E) x - 1) * (algebraMap E (𝔸f E) y - 1) * idem_mul_self S

@[simp]
lemma diagonalAtPlaces_eq {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E) :
    diagonalAtPlaces S x = idem S * algebraMap E (𝔸f E) x + (1 - idem S) := rfl

open scoped _root_.Classical in
/-- The component of `diagonalAtPlaces S x` at `w` is `x` if `w ∈ S` and `1` otherwise. -/
lemma diagonalAtPlaces_apply {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E)
    (w : FinPlace E) :
    diagonalAtPlaces S x w = if w ∈ S then algebraMap E (𝔸f E) x w else 1 := by
  by_cases hw : w ∈ S <;> simp [hw]

end New

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

/-- For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of
`E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic
valuation. -/
lemma valuation_map_relDifferentGen (f : 𝓞 (P.E s) →+* 𝓞 (P.E s)) (hf : Function.Injective f)
    (w : FinPlace (P.E s)) :
    w.valuation (P.E s) (f (P.relDifferentGen s)).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by
  -- `f ζ` is again a primitive `q₁`-th root of unity, so `f relDifferentGen` and `relDifferentGen`
  -- both generate the different of `E / K`.
  have h_map : f (P.relDifferentGen s) =
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (f (P.zetaInt s)) := by
    simp [← eval_map_apply, ← derivative_map]
  have h_span : span {f (P.relDifferentGen s)} = span {P.relDifferentGen s} := by
    rw [h_map, ← differentIdeal_eq_span_derivative_cyclotomic
      (isPrimitiveRoot_zetaInt.map_of_injective hf),
      differentIdeal_eq_span_relDifferentGen]
  simp only [coe_eq_algebraMap, valuation_of_algebraMap, intValuation_def, ← span_singleton_eq_bot,
    h_span]

/-- The generator `relDifferentGen` of the different of `E/K` has the same valuation at a finite
place `w` and at its conjugate `w̄`. -/
lemma valuation_star_relDifferentGen (w : FinPlace (P.E s)) :
    (star w).valuation (P.E s) (P.relDifferentGen s).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by
  rw [← valuation_map_relDifferentGen (starRingEnd _) star_injective (star w)]
  exact valuation_star w _

/-- A finite place that divides the generator `relDifferentGen` of the different of `E/K` divides
`betaKInE = (1 + √-d) / 2` or its conjugate. -/
lemma betaKInE_mem_or_star_mem {w : FinPlace (P.E s)} (h_mem : P.relDifferentGen s ∈ w.asIdeal) :
    P.betaKInE s ∈ w.asIdeal ∨ star (P.betaKInE s) ∈ w.asIdeal := by
  -- `relDifferentGen` divides `q₁`, whose primes divide `(d + 1) / 4 = betaKInE * star betaKInE`
  have h_q₁_dvd : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.q₁ s := by
    have h_ne : (P.d + 1) / 4 ≠ 0 := by grind [P.sixty_four_lt_d]
    refine (Nat.dvd_pow_self_iff (NeZero.ne _) h_ne).2 fun q hq ↦ ?_
    obtain ⟨hq_prime, hq_dvd, -⟩ := mem_primeFactors.1 hq
    exact hq_prime.mem_primeFactors (P.dvd_d_add_one_div_four_of_dvd_q₁ hq_prime hq_dvd) h_ne
  have h_dvd : P.relDifferentGen s ∣ (P.betaKInE s * star (P.betaKInE s)) ^ P.q₁ s := by
    rw [star_betaKInE, betaKInE_mul_one_sub, ← cast_pow]
    exact relDifferentGen_dvd_q₁.trans (cast_dvd_cast h_q₁_dvd)
  exact w.isPrime.mem_or_mem (w.isPrime.mem_of_pow_mem _ (mem_of_dvd _ h_dvd h_mem))

/-- The finite idele `α` of `E`: its component is the inverse of the generator `relDifferentGen` of
the different of `E / K` at the places dividing `betaKInE = (1 + √-d) / 2`, and `1` at the other
places. -/
noncomputable def α (P : Parameters) (s : ℕ) : (𝔸f (P.E s))ˣ :=
  Units.map (diagonalAtPlaces {w : FinPlace (P.E s) | P.betaKInE s ∈ w.asIdeal})
    (Units.mk0 (P.relDifferentGen s).val (P.relDifferentGen_ne_zero s))⁻¹

open scoped _root_.Classical in
/-- At each finite place `w` of `E`, the component of the idele `α` is the image of the inverse of
`relDifferentGen` if `betaKInE ∈ w`, and `1` otherwise. -/
lemma alpha_apply (w : FinPlace (P.E s)) :
    (P.α s).val w = if P.betaKInE s ∈ w.asIdeal then
      algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val⁻¹ w else 1 :=
  diagonalAtPlaces_apply _ _ w

open scoped _root_.Classical in
/-- At each finite place `w` of `E`, the component of the idele `α⁻¹` is the image of
`relDifferentGen` if `betaKInE ∈ w`, and `1` otherwise. -/
lemma inv_alpha_apply (w : FinPlace (P.E s)) :
    (P.α s)⁻¹.val w = if P.betaKInE s ∈ w.asIdeal then
      algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w else 1 :=
  diagonalAtPlaces_apply _ _ w

/-- The idele `α⁻¹` is integral: it lies in `Ô`, the finite adeles integral at every place. -/
lemma inv_alpha_mem : (P.α s)⁻¹.val ∈ Ô (P.E s) := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [inv_alpha_apply]
  split_ifs <;> simp [valuation_le_one]

open scoped _root_.Classical in
/-- The valuation of `α` at `w` is the inverse of that of `relDifferentGen` if `w` divides
`betaKInE`, and `1` otherwise. -/
lemma v_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.α s).val w) =
      if P.betaKInE s ∈ w.asIdeal then (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹ else
        1 := by
  rw [alpha_apply]
  split_ifs <;> simp

open scoped _root_.Classical in
/-- The valuation of `star α` (the complex conjugate of `α`) at `w` is the inverse of that of
`relDifferentGen` if `w` divides the conjugate `star betaKInE` of `betaKInE`, and `1` otherwise. -/
lemma v_star_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v (star (P.α s).val w) = if star (P.betaKInE s) ∈ w.asIdeal then
      (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹ else 1 := by
  rw [finAdele_star_apply, v_conjLoc, v_alpha_apply, valuation_star_relDifferentGen]
  simp only [mem_star_place]

/-- Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing
`betaKInE = (1 + √-d) / 2` and `1` elsewhere. At every finite place `w` the product
`α * star α.val * P'(ζ)` is a unit, where `star` is complex conjugation: its valuation equals
`1`. -/
lemma v_alpha_mul_star_mul_relDifferentGen (w : FinPlace (P.E s)) :
    Valued.v ((P.α s * star (P.α s).val * (P.relDifferentGen s).val) w) = 1 := by
  classical
  set t : WithZero (Multiplicative ℤ) := w.valuation (P.E s) (P.relDifferentGen s).val with ht
  have ht_ne : t ≠ 0 := by simp [ht]
  suffices h_cases : (if P.betaKInE s ∈ w.asIdeal then t⁻¹ else 1) *
      (if star (P.betaKInE s) ∈ w.asIdeal then t⁻¹ else 1) * t = 1 by
    rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, v_alpha_apply, v_star_alpha_apply]
    simpa [ht] using h_cases
  -- No place divides both `betaKInE` and its conjugate `1 - betaKInE`. At a place dividing one of
  -- them, one of `α`, `star α` cancels `relDifferentGen`; elsewhere `relDifferentGen` is a unit.
  split_ifs with h_mem h_star h_star
  · rw [star_betaKInE, w.asIdeal.sub_mem_iff_left h_mem] at h_star
    exact absurd h_star w.isPrime.one_notMem
  · rw [mul_one, inv_mul_cancel₀ ht_ne]
  · rw [one_mul, inv_mul_cancel₀ ht_ne]
  · rw [one_mul, one_mul]
    exact (valuation_eq_one_iff_notMem w).2 fun h ↦ (betaKInE_mem_or_star_mem h).elim h_mem h_star

/-- The order `q₁` of `ζ` is a multiple of `12`. -/
lemma twelve_dvd_q₁ : 12 ∣ P.q₁ s :=
  (show 12 ∣ 18480 by norm_num).trans (P.dvd_q₀.mul_right (towerDeg s))

/-- The powers of `ζ`, that is the roots of unity of `E` (see `exists_zeta_pow_eq`), have norm `1`
over `K`. -/
lemma norm_zeta_pow_eq_one (k : ℕ) : Algebra.norm P.K (P.ζ s ^ k) = 1 := by
  have h_ne_two : P.q₁ s ≠ 2 := fun h ↦ by simpa [h] using twelve_dvd_q₁ (P := P) (s := s)
  rw [map_pow, isPrimitiveRoot_zeta.norm_eq_one h_ne_two (P.irreducible_cyclotomic s), one_pow]

/-- For the chosen primitive `q₁`-th root of unity `ζ` of `E = K(ζ)`, the element `ζ - 1` has norm
`1` over `K`. -/
lemma norm_zeta_sub_one_eq_one : Algebra.norm P.K (P.ζ s - 1) = 1 := by
  -- The norm is the value at 1 of the cyclotomic polynomial, which is 1 because `q₁`, a multiple
  -- of 2 and of 3, is no prime power.
  have h_dvd : 12 ∣ P.q₁ s := twelve_dvd_q₁
  have h_two_lt : 2 < P.q₁ s := lt_of_lt_of_le (by norm_num) (le_of_dvd (NeZero.pos _) h_dvd)
  have h_not_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ≠ P.q₁ s := by
    intro h_eq
    rw [← h_eq] at h_dvd
    have h_two : 2 = p := prime_eq_prime_of_dvd_pow prime_two hp (.trans (by norm_num) h_dvd)
    have h_three : 3 = p := prime_eq_prime_of_dvd_pow prime_three hp (.trans (by norm_num) h_dvd)
    omega
  rw [isPrimitiveRoot_zeta.sub_one_norm_eq_eval_cyclotomic h_two_lt (P.irreducible_cyclotomic s),
    eval_one_cyclotomic_not_prime_pow h_not_prime_pow, Int.cast_one]

/-- For parameters `P` and a level `s`, every root of unity of the CM field `E = P.E s = K(ζ)`,
with `K = ℚ(√-d)`, is `δ / δ̄` for a unit `δ` of norm `1` over `K`. Here `star` is complex
conjugation, and the norm is written as the product, over the infinite places `w` of `E`, of the
images of `δ` under the embeddings `Φ w : E → ℂ` over `K` chosen at these places. -/
lemma exists_unit_prod_phi_eq_one_and_mul_star_eq (y : P.E s) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 (P.E s))ˣ, ∏ w : InfinitePlace (P.E s), Φ w (δ : P.E s) = 1 ∧
      y * star (δ : P.E s) = δ := by
  -- With `y = ζ ^ k` take `δ = η ^ k`, where `η = i (ζ - 1)`, `i = ζ ^ m` and `q₁ = 4 m`.
  obtain ⟨k, -, rfl⟩ := exists_zeta_pow_eq hy
  obtain ⟨m, hm⟩ : 4 ∣ P.q₁ s := (show 4 ∣ 12 by norm_num).trans twelve_dvd_q₁
  let η : 𝓞 (P.E s) := P.zetaInt s ^ m * (P.zetaInt s - 1)
  have hη_val : η.val = P.ζ s ^ m * (P.ζ s - 1) := rfl
  have hη_norm : Algebra.norm P.K η.val = 1 := by
    rw [hη_val, map_mul, norm_zeta_pow_eq_one, norm_zeta_sub_one_eq_one, one_mul]
  have hη_norm_int : RingOfIntegers.norm P.K η = 1 := ext hη_norm
  have hη_unit : IsUnit η := (isUnit_norm P.K).1 (by simp [hη_norm_int])
  have hi_sq : P.ζ s ^ m * P.ζ s ^ m = -1 := by
    rw [← pow_add]
    exact (isPrimitiveRoot_zeta.pow (NeZero.pos _) (by omega)).eq_neg_one_of_two_right
  have hi_star : star (P.ζ s ^ m) = -P.ζ s ^ m := by
    rw [star_pow, star_zeta, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hi_sq)
  have hη_star : P.ζ s * star η.val = η.val := by
    rw [hη_val, star_mul', hi_star, star_sub, star_one, star_zeta]
    linear_combination -P.ζ s ^ m * mul_inv_cancel₀ (isPrimitiveRoot_zeta.ne_zero (ne (P.q₁ s)))
  have hδ_val : ((hη_unit.unit ^ k : (𝓞 (P.E s))ˣ) : P.E s) = η.val ^ k := by simp
  refine ⟨hη_unit.unit ^ k, ?_, by rw [hδ_val, star_pow, ← mul_pow, hη_star]⟩
  rw [prod_phi_eq_norm, hδ_val, map_pow, hη_norm, one_pow, OneMemClass.coe_one]

/-- Let `α = P.α s` be the finite idele of `E` whose component is `1 / P'(ζ)` at the places dividing
`betaKInE = (1 + √-d) / 2` and `1` elsewhere. At every finite place `w` of `E`, the order of
`(-1/√-d) α ᾱ` is minus the order `m` of the different of `E/ℚ`: its multiplicative valuation is
`exp m`. -/
lemma v_neg_inv_sqrtNegDInE_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) * (P.α s).val *
        star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
  -- The different is generated by `P'(ζ) √-d`, and `α * star α * P'(ζ)` is a local unit.
  have h_different :
      w.valuation (P.E s) (P.relDifferentGen s).val * w.valuation (P.E s) (P.sqrtNegDInE s).val =
        WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ)) := by
    rw [differentIdeal_eq_span_relDifferentGen_mul, ← w.intValuation_eq_exp_neg_multiplicity
      (ne_zero_of_differentIdeal_eq_span differentIdeal_eq_span_relDifferentGen_mul), map_mul]
    exact congrArg₂ HMul.hMul (valuation_of_algebraMap w _) (valuation_of_algebraMap w _)
  have h_unit : Valued.v ((P.α s).val w) * Valued.v (star (P.α s).val w) =
      (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa using v_alpha_mul_star_mul_relDifferentGen w)
  have h_sqrt : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) w) =
      (w.valuation (P.E s) (P.sqrtNegDInE s).val)⁻¹ := by simp
  rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, h_sqrt, mul_assoc, h_unit,
    ← mul_inv, mul_comm, h_different, WithZero.exp_neg, inv_inv]

/-- `-1/√(-d)`, the idele `α` and a splitting character `υ` are Weil data for `E`. The character
`υ` exists because every root of unity is `δ / δ̄` for a unit `δ` of norm `1` over `K`. -/
noncomputable instance instWeilDataE : WeilData (P.E s) :=
  letI : SplittingChar (P.E s) :=
    (nonempty_splittingChar exists_unit_prod_phi_eq_one_and_mul_star_eq).some
  { j := -(P.sqrtNegDInE s).val⁻¹
    star_j := by simp [← map_star_CM]
    im_pos := by simp [pos]
    α := P.α s
    self_dual := v_neg_inv_sqrtNegDInE_mul_alpha_mul_star
    isIntegral_traceOne := by simp [sqrtNegDInE, map_ofNat, isIntegral_coe]
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }

/-- The purely imaginary element `ȷ` of the Weil data of `E` is `-1/√(-d)`. -/
lemma weilData_j_eq : (WeilData.j : P.E s) = -(P.sqrtNegDInE s : P.E s)⁻¹ := rfl

/-- The number `(1 - ȷ⁻¹) / 2` is the generator `(1 + √(-d)) / 2` of the integers of `K`. -/
lemma traceOne_eq_betaKInE : (WeilData.traceOne : P.E s) = P.betaKInE s := by
  simp [WeilData.traceOne, weilData_j_eq, sqrtNegDInE, map_ofNat]

end New.Parameters

end WeilDataOfE

/-!
## The number s₀ and the absolute values of its conjugates

The number s₀ = `New.Parameters.vacuumRoot` is the principal `f`-th root of `(chiFin α)⁻¹`, where
`f` is the number of infinite places of `E`.
-/

namespace New.Parameters

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Circle _root_.Circle _root_.NumberField.InfinitePlace

/-- The principal f-th root of the complex number (chiFin α)⁻¹ = υ(α)⁻¹|α|^(1/2), where
α = `New.Parameters.α`, υ is the splitting character of the Weil data of E, |α| is the idele norm
and f is the number of infinite places of E. -/
noncomputable def vacuumRoot (P : Parameters) (s : ℕ) : ℂ :=
  (chiFin (α P s))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹

/-- The power of `s₀ = vacuumRoot P s` by the number of infinite places of `E` is `(chiFin α)⁻¹`,
where `chiFin α = υ(α) |α|^(-1/2)` for the idele `α` and the splitting character `υ` of `E`. -/
lemma vacuumRoot_pow_numInfPlaces (P : Parameters) (s : ℕ) :
    vacuumRoot P s ^ Core.numInfPlaces (P.E s) = (chiFin (P.α s))⁻¹ := by
  rw [vacuumRoot, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]

/-- A positive power of `chiFin α` lies in `K`: it is the norm to `K` of an element of `E`. -/
lemma exists_chiFin_alpha_pow_mem (P : Parameters) (s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ chiFin (P.α s) ^ k ∈ K P := by
  obtain ⟨k, hk, y, -, hy⟩ := WeilData.exists_chiFin_pow_eq_prod (P.α s)
  have h_norm : chiFin (P.α s) ^ k = Algebra.norm P.K (starRingEnd (P.E s) y) := by
    rw [hy, prod_phi_eq_norm]
  exact ⟨k, hk, by simp [h_norm]⟩

/-- A positive power of `s₀ = vacuumRoot P s`, a root of `(chiFin α)⁻¹`, lies in `K = ℚ(√-d)`. -/
lemma exists_vacuumRoot_pow_mem (P : Parameters) (s : ℕ) :
    ∃ n : ℕ, 0 < n ∧ vacuumRoot P s ^ n ∈ K P := by
  obtain ⟨k, hk, h_mem⟩ : ∃ k : ℕ, 0 < k ∧ chiFin (P.α s) ^ k ∈ K P :=
    exists_chiFin_alpha_pow_mem P s
  refine ⟨Core.numInfPlaces (P.E s) * k, Nat.mul_pos Fintype.card_pos hk, ?_⟩
  simpa [pow_mul, vacuumRoot_pow_numInfPlaces] using h_mem

/-- The idele norm of the finite idele `α = P.α s`, extended by `1` at infinity, is the product of
the absolute values of the generator `relDifferentGen` of the different of `E/K` at all infinite
places `v` of `E` (the type `P.Φ s`). -/
lemma ideleAbs_alpha_eq_prod (P : Parameters) (s : ℕ) :
    ideleAbs (finIdeleIncl (P.α s)) = ∏ v : P.Φ s, v (P.relDifferentGen s).val := by
  -- `α * star α * relDifferentGen` is a unit at all finite places, so its idele norm comes from the
  -- infinite places, while `relDifferentGen` has idele norm one (product formula).
  let a : (𝔸 (P.E s))ˣ := finIdeleIncl (P.α s)
  let y : (P.E s)ˣ := .mk0 (P.relDifferentGen s).val (P.relDifferentGen_ne_zero s)
  let x : (𝔸 (P.E s))ˣ := a * star a * y.map (toAdele (E := P.E s))
  have h_unit (w : FinPlace (P.E s)) : Valued.v (x.val.snd w) = 1 := by
    simpa [x, a, y] using v_alpha_mul_star_mul_relDifferentGen w
  refine (pow_left_inj₀ (by simp [ideleAbs_nonneg_and_ne_zero]) (by positivity) two_ne_zero).1 ?_
  calc ideleAbs a ^ 2 = ideleAbs x := by
        rw [map_mul, map_mul, ideleAbs_star, ideleAbs_toAdele, mul_one, sq]
    _ = ∏ v : P.Φ s, ‖x.val.fst v‖ ^ 2 := ideleAbs_eq_prod_of_v_eq_one h_unit
    _ = (∏ v : P.Φ s, v (P.relDifferentGen s).val) ^ 2 := by simp [x, a, y, prod_pow, ← apply]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. Let
`α = P.α s` be the finite idele of `E` with component `1 / P'(ζ)` at the places dividing
`(1 + √-d) / 2` and `1` elsewhere. The number `s₀ = vacuumRoot P s` is the principal `f`-th root of
`υ(α)⁻¹ |α|^(1/2)`, with `|α|` the idele norm. For every automorphism `σ` of `ℂ` over `K`, the
square `‖σ s₀‖ ^ 2` is the root discriminant of `E` divided by `√d`. -/
lemma norm_gal_vacuumRoot (P : Parameters) (s : ℕ) (σ : Gal(ℂ/K P)) :
    ‖σ (vacuumRoot P s)‖ ^ 2 = rootDiscr (P.E s) / √P.d := by
  -- A power of `s₀` lies in `K`, so `σ` fixes it and preserves the absolute value of `s₀`.
  have h_norm : ‖σ (vacuumRoot P s)‖ = ‖vacuumRoot P s‖ := by
    obtain ⟨n, hn_pos, h_mem⟩ : ∃ n : ℕ, 0 < n ∧ vacuumRoot P s ^ n ∈ K P :=
      exists_vacuumRoot_pow_mem P s
    have h_fixed : σ (vacuumRoot P s ^ n) = vacuumRoot P s ^ n := σ.commutes ⟨_, h_mem⟩
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn_pos.ne', ← norm_pow, ← map_pow, h_fixed,
      norm_pow]
  -- Raise both sides to the number `f` of infinite places. As `vacuumRoot ^ f = (chiFin α)⁻¹`, the
  -- left side becomes the idele norm of `α`; as `rootDiscr ^ f = ∏ v, v deltaE` and
  -- `v deltaE = v relDifferentGen * √d`, the right side becomes `∏ v, v relDifferentGen`.
  set f : ℕ := Core.numInfPlaces (P.E s) with hf
  have h_sqrt_pos : 0 < √(P.d : ℝ) := by simpa using NeZero.pos P.d
  have h_disc_pos : 0 < rootDiscr (P.E s) := rootDiscr_pos _
  rw [h_norm, ← pow_left_inj₀ (n := f) (by positivity) (by positivity) Fintype.card_ne_zero]
  calc (‖vacuumRoot P s‖ ^ 2) ^ f = (‖chiFin (P.α s)‖ ^ 2)⁻¹ := by
        rw [pow_right_comm, ← norm_pow, vacuumRoot_pow_numInfPlaces, norm_inv, inv_pow]
    _ = ideleAbs (finIdeleIncl (P.α s)) := by
        simp [chiFin, chiAdelic, norm_coe, ideleAbs_nonneg_and_ne_zero]
    _ = (∏ v : P.Φ s, v (P.deltaE s).val) / √P.d ^ f := by
        simp [ideleAbs_alpha_eq_prod, infinitePlace_apply_deltaE, prod_mul_distrib, hf,
          h_sqrt_pos.ne']
    _ = (rootDiscr (P.E s) / √P.d) ^ f := by rw [prod_deltaE_eq_rootDiscr_pow, div_pow]

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SiegelLemma
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`New.HasPrimitiveRoot5040`: `E` contains a primitive `5040`-th root of unity). A subspace is cut
out by lattice vectors; a power of the product of their norms is bounded by an explicit constant,
depending on the degree, the codimension and the root discriminant, times its discriminant. Source:
E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
-/

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

lemma finAdeleMatrix_conjTranspose (M : Matrix m n E) :
    finAdeleMatrix Mᴴ = (finAdeleMatrix M)ᴴ := by aesop

omit [IsCMField E] in
@[simp]
lemma finAdeleMatrix_smul (M : Matrix m n E) (a : E) :
    finAdeleMatrix (a • M) = (a : 𝔸f E) • finAdeleMatrix M := by aesop

/-! ### Splitting along a kernel -/

/-! ### The discriminant of the integral points of a subspace -/

variable [HasPrimitiveRoot5040 E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)}

/-- Let `E` be a CM field containing a primitive `5040`-th root of unity, and let the finite adelic
matrix `H` have a left inverse `L`. A subspace `V` of `E^σ` of dimension `s` has a basis `y` (the
columns of a left invertible matrix over `E`) and an `a ∈ GL_s(𝔸_f)` such that `H y a` is
primitive: it has entries in `Ô` and a left inverse with entries in `Ô`. -/
lemma exists_isPrimitiveMatrix_mul_finAdeleMatrix (hLH : L * H = 1) (V : Submodule E (σ → E))
    {s : ℕ} (hs : finrank E V = s) :
    ∃ᵉ (y : Matrix σ (Fin s) E) (a : GL (Fin s) (𝔸f E)),
      HasLeftInv y ∧ colSpan y = V ∧ IsPrimitiveMatrix (Ô E) (H * (finAdeleMatrix y * a.val)) := by
  classical
  subst hs
  obtain ⟨y, ⟨l, hl⟩, hy⟩ := exists_hasLeftInv_colSpan_eq V
  have h_left : finAdeleMatrix l * L * (H * finAdeleMatrix y) = 1 := by
    simp [← L.mul_assoc, hLH, hl, ← Matrix.map_mul, Matrix.mul_assoc]
  obtain ⟨a, -, ha⟩ := exists_preimageLattice_eq_colLattice ⟨finAdeleMatrix l * L, h_left⟩
  exact ⟨y, a, ⟨l, hl⟩, hy, by rwa [← H.mul_assoc]⟩

open scoped _root_.Classical in
/-- Let `H` have a left inverse `L`. This is a chosen matrix `m = y a`, with the columns of `y` a
basis of `V` over `E`, `a` invertible over `𝔸_f` and `H m` primitive over `Ô` (integral, with an
integral left inverse); it exists by `exists_isPrimitiveMatrix_mul_finAdeleMatrix`. -/
@[irreducible]
def sublatticeBasis (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    {m : Matrix σ (Fin (finrank E V)) (𝔸f E) //
      IsPrimitiveMatrix (Ô E) (H * m) ∧
      ∃ᵉ (y : Matrix σ (Fin (finrank E V)) E) (a : GL (Fin (finrank E V)) (𝔸f E)),
        HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMatrix y * a.val} :=
  Nonempty.some <| by
    obtain ⟨y, a, hy_inv, hy_span, h_prim⟩ := exists_isPrimitiveMatrix_mul_finAdeleMatrix hLH V rfl
    exact ⟨finAdeleMatrix y * a.val, h_prim, y, a, hy_inv, hy_span, rfl⟩

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

end New.Filling

end
end GRHReadable
end


