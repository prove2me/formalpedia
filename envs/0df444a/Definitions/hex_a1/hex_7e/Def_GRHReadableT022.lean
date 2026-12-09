-- Prove2me | Definitions.hex_a1.hex_7e.Def_GRHReadableT022
-- name    : GRHReadableT022
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:28:08.35931+00:00
-- url     : https://prove2.me/theorems/a17e4c30-cbc8-53cc-a75b-87c6aae96677
-- title:
--   Definitions bundle GRHReadableT022 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 176 declarations of that development: 43 definitions, 5 inductive types or structures, 3 instances, 123 theorems and 2 other declarations. The definitions and types are `GRHReadable.New.Fock.realAction`, `GRHReadable.New.Fock.realCoordSum`, `GRHReadable.New.Fock.realMultiplier`, `GRHReadable.New.G.ofMatrix`, `GRHReadable.New.HCParam.dsKernel`, `GRHReadable.New.HCParam.formalDegree`, `GRHReadable.New.HeckeChar.atUniformizer`, `GRHReadable.New.IsConjApart`, `GRHReadable.New.IsIntegralUnit`, `GRHReadable.New.IsSaturating`, `GRHReadable.New.LocProd`, `GRHReadable.New.QuotSpan`, `GRHReadable.New.SemilocalField`, `GRHReadable.New.Space.move`, `GRHReadable.New.Space.neg`, `GRHReadable.New.Space.reindex`, `GRHReadable.New.Space.sum`, `GRHReadable.New.SplittingChar`, `GRHReadable.New.TameLocalChar`, `GRHReadable.New.WeilData`, `GRHReadable.New.WeilData.scaleIdele`, `GRHReadable.New.WeilData.traceOne`, `GRHReadable.New.adelicHeisenberg`, `GRHReadable.New.adelicSum`, `GRHReadable.New.chiAdelic`, `GRHReadable.New.chiFin`, `GRHReadable.New.denominatorIdele`, `GRHReadable.New.finMultiplier`, `GRHReadable.New.glMultiplier`, `GRHReadable.New.invOnUnits`, `GRHReadable.New.latticeMeasure`, `GRHReadable.New.liftResidue`, `GRHReadable.New.realSigns`, `GRHReadable.New.reduceGL`, `GRHReadable.New.saturatingElem`, `GRHReadable.New.signedSpace`, `GRHReadable.New.stdLattice`, `GRHReadable.New.stdLattice.cocycleSubmodule`, `GRHReadable.New.stdLattice.finHeisenberg`, `GRHReadable.New.stdLattice.finProjAction` and 8 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.LocalFactors`, `Lib.Adelic.Unitary.ComponentsAndBlockSums`, `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.Adelic.Unitary.Defs`, `Lib.Adelic.Unitary.GramMatrix`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Adelic.Unitary.WeakApproximation`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.General.Algebra.FittingIdealsAndLengths`, `Lib.General.LinearAlgebra.HermiteForm`, `Lib.General.LinearAlgebra.PartnerAlgebra`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Construction.FiniteCocycle`, `Lib.Weil.Construction.FiniteMultiplier`, `Lib.Weil.Construction.WeilData`, `Lib.Weil.Fock.Basic`.
--
--   **Imports.** It imports the bundles `GRHReadableT013` and `GRHReadableT014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT032`, `GRHReadableT033`, `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT042` and `GRHReadableT043`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fd.hex_3b.Def_GRHReadableT013
import Definitions.hex_2b.hex_b9.Def_GRHReadableT014

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.invTransposeGL_mem_intGL _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- An element of the finite adelic unitary group G_f lies in its integral subgroup K_0 =
`New.stdLevel` iff its entries lie in the integral finite adeles `Ô E`. -/
lemma mem_stdLevel {g : Gf E n} : g ∈ stdLevel E n ↔ ∀ i j : n, g.val i j ∈ Ô E := by
  -- The inverse of a unitary matrix is its conjugate transpose, and `Ô E` is stable under `star`.
  rw [stdLevel, Subgroup.mem_subgroupOf]
  refine mem_intGL.trans (and_iff_left_of_imp fun h i j ↦ ?_)
  simpa [← U.inv_val_eq_conjTranspose, ← conjTranspose_apply] using star_mem_Ô (h j i)

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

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
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.ComponentsAndBlockSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Components of unitary adelic points at places; sums and moves of hermitian spaces

Elements of the finite adelic unitary group `New.Gf` of a CM field are studied through their
components `g.atPlace w`. The component at `w̄` is determined by the one at `w`, and is `1` exactly
when that one is, so supports have the form `S ∪ S̄`. Elements are cut along the idempotent
`New.idem` of a set of places. A hermitian space with a point `New.Space E n s` is a matrix `J` over
`E` together with `x` in `GL n (𝔸 E)` such that `xᴴ J x` is the diagonal matrix of the signs `s` at
infinity and `1` at the finite places.

## Main definitions and results

* `New.Gf.componentOn`: keeps the components at `S ∪ S̄` and replaces the others by `1`.
* `New.Gf.exists_supportedOn_mul_trivialOn`: splitting into a part supported on `S ∪ S̄` and one
  trivial there.
* `New.Gf.mem_of_stdLevel_le_of_supportedOn_le`: `New.stdLevel` and the elements supported at one
  pair `w, w̄` generate the group.
* `New.range_ofSplitPlace`, `New.ofSplitPlaces`: elements with prescribed components at split
  places.
* `New.U.sum`, `New.G.sum`, `New.Space.sum`: block diagonal sums.
* `New.G.neg`, `New.Space.neg`: passing from signs `s` to `-s` (and from `J` to `-J`).
* `New.signedSpace`: the standard space with matrix `diag(s)`.

Notions from other files:
* `New.idem`: The finite adele with component 1 at the places of a set and 0 elsewhere.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.
* `New.G`: The adelic unitary group G = G_∞ × G_f (an element `g` has adelic matrix `g.adeleMatrix`)
  for signs s at the infinite places and the identity matrix at the finite places.
* `New.stdForm`: The diagonal adelic matrix that is diag(s) at infinity and 1 at the finite places.
-/

noncomputable section

/-!
## Components at sets of places and elements at split places

Conventions: `star` is complex conjugation, on places too; `New.Gf.supportedOn` is the subgroup
trivial outside `S ∪ S̄` and `New.Gf.trivialOn` the one trivial on `S`; `New.localIntGL` is
`GL_n(O_w)`, and `New.stdLevel` is the subgroup of `New.Gf` of integral matrices with integral
inverse.
-/

namespace New

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Filter _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MonoidHom _root_.MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

/-- The set S of finite places is disjoint from its complex conjugate: its places are not
self-conjugate, and it holds at most one place of each conjugate pair. -/
abbrev _root_.GRHReadable.Set.IsConjDisjoint : Prop := Disjoint S (star ⁻¹' S)

variable {S w}

/-! ### Integrality and supports in the unitary group -/

/-- The component of an element of the finite adelic unitary group lies in
`localIntGL n w = GL_n(O_w)` for all but finitely many places `w`. -/
lemma Gf.eventually_atPlace_mem_localIntGL :
    ∀ᶠ w : FinPlace E in cofinite, g.atPlace w ∈ localIntGL n w := by
  -- each entry of `g` and of `g⁻¹` is a finite adele, so integral at almost all places
  have h_entries (k : Gf E n) (i j : n) :
      ∀ᶠ w : FinPlace E in cofinite, (k.atPlace w).val i j ∈ LocInt w := (k.val i j).property
  -- keep `∀ᶠ` folded, and the inverse as a unit, so that `mem_intGL` applies
  simpa [-eventually_cofinite, -coe_units_inv, mem_intGL, map_inv]
    using And.intro (h_entries g) (h_entries g⁻¹)

/-! ### The part supported on `S ∪ S̄`, and generation by local elements -/

lemma Gf.componentOn_mem_supportedOn : componentOn n S g ∈ supportedOn n S := by simp_all

lemma Gf.componentOn_mem_stdLevel (hg : g ∈ stdLevel E n) : componentOn n S g ∈ stdLevel E n := by
  grind [atPlace_componentOn, mem_stdLevel_iff, one_mem]

/-- Every `g` in the finite adelic unitary group is a product `a * b` with `a` supported on `S ∪ S̄`
and `b` trivial at the places of `S`, such that `a` and `b` lie in the integral subgroup `stdLevel`
whenever `g` does. -/
lemma Gf.exists_supportedOn_mul_trivialOn (S : Set (FinPlace E)) (g : Gf E n) :
    ∃ a ∈ supportedOn n S, ∃ b ∈ trivialOn n S,
      g = a * b ∧ (g ∈ stdLevel E n → a ∈ stdLevel E n ∧ b ∈ stdLevel E n) := by
  -- at a place of `S` the component of the second factor is `g⁻¹ * g = 1`
  refine ⟨componentOn n S g, componentOn_mem_supportedOn, componentOn n S g⁻¹ * g, by simp_all,
    by simp [map_inv], fun hg ↦ ⟨componentOn_mem_stdLevel hg, ?_⟩⟩
  exact mul_mem (componentOn_mem_stdLevel (inv_mem hg)) hg

/-- A subgroup `H` of the finite adelic unitary group that contains the integral subgroup `stdLevel`
and, for every finite place `w`, all elements supported on `{w, w̄}` contains every element of the
group. -/
lemma Gf.mem_of_stdLevel_le_of_supportedOn_le {H : Subgroup (Gf E n)} (h_std : stdLevel E n ≤ H)
    (h_local : ∀ w : FinPlace E, supportedOn n ({w} : Set (FinPlace E)) ≤ H) (g : Gf E n) :
    g ∈ H := by
  -- `g` is integral outside a finite set `S` of places; induct on `S`.
  obtain ⟨S, hS, hg : ∀ w ∉ S, g.atPlace w ∈ localIntGL n w⟩ :=
    hasBasis_cofinite.eventually_iff.1 g.eventually_atPlace_mem_localIntGL
  induction S, hS using Set.Finite.induction_on generalizing g with
  | empty => exact h_std (mem_stdLevel_iff.2 fun w ↦ hg w (Set.notMem_empty w))
  | @insert v S _ _ ih =>
    -- Split off the components at `v` and its conjugate: `g = a * b`.
    obtain ⟨a, ha, b, hb, rfl, -⟩ := g.exists_supportedOn_mul_trivialOn {v}
    refine mul_mem (h_local v ha) (ih b fun w hwS ↦ ?_)
    -- Where `b` is not trivial, `w ≠ v` and `a` is trivial, so `b` agrees with `a * b`.
    by_cases hb1 : b.atPlace w = 1
    · simp [hb1]
    · have ha1 : a.atPlace w = 1 := (atPlace_eq_one_or ha hb w).resolve_right hb1
      have hwv : w ≠ v := fun h ↦ hb1 (mem_trivialOn.1 hb w h)
      simpa [ha1] using hg w (by simp [hwv, hwS])

end ComponentsAtPlaces

end New

/-!
## Constructions on hermitian spaces with a point

Negation of spaces and the standard spaces need an element of norm `-1` in the integral finite
adeles (`New.Weil.normNegOne`), which exists under the hypothesis `New.HasPrimitiveRoot5040`: the
field contains a primitive root of unity of order `5040`.
-/

section SpaceOperations

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {E : Type*} [Field E] [CMType E] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ} (V : Space E n s) (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

variable [HasPrimitiveRoot5040 E]

/-! ### A unit of norm `-1` and the standard spaces -/

open _root_.GRHReadable.New.Weil

variable (E)

/-- If `E` contains a primitive root of unity of order 5040, the standard space with matrix
diag(s). Its point is diagonal, with entry 1 where s_i = 1 and `normNegOneIdele E` (the idele
with finite part of norm −1) where s_i = −1. -/
def signedSpace (s : n → ℤˣ) : Space E n s where
  J := diagonal fun i ↦ s i
  x := diagGL fun i ↦ if s i = 1 then 1 else normNegOneIdele E
  gram_point := by
    -- where `s i = -1` the norm `-1` of the finite part cancels the sign
    simp_all [apply_ite, ite_apply, normNegOneIdele, funext_iff, stdForm, Prod.ext_iff,
      Int.units_ne_iff_eq_neg]

variable {E}

namespace Space

/-! ### Operations on spaces -/

/-- For spaces V, W with signs s, t, the space with concatenated signs whose matrix and point
are the block diagonal sums of those of V and W. -/
def sum (W : Space E m t) : Space E (n ⊕ m) (s ⊕ᵥ t) where
  J := V.J.fromBlocks 0 0 W.J
  x := blockGL (V.x, W.x)
  gram_point := by
    simp [fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, gram_point, stdForm]

/-- For a space V with signs s and an index bijection carrying s to t, the space with signs t
obtained by relabelling its matrix and point. -/
def reindex : Space E m t where
  J := V.J.reindex e e
  x := reindexGL e V.x
  gram_point := by
    subst h
    simp [← submatrix_map, gram_point, stdForm]

/-- If `E` contains a primitive root of unity of order 5040 and (J, x) is a space with signs s,
the space with signs −s, matrix −J and point x multiplied by the scalar `normNegOneIdele E`, the
idele that is 1 at infinity and whose finite part has norm −1. -/
def neg : Space E n (-s) where
  J := -V.J
  x := normNegOneIdele E • V.x
  gram_point := by
    -- At the finite places the norm `-1` of the scaling factor cancels the sign of `-V.J`.
    simp [Matrix.map_neg, normNegOneIdele, Units.smul_def, ← diagonal_smul, gram_point, stdForm,
      Prod.ext_iff, funext_iff]
    grind [star_normNegOne_mul_self]

/-- For a space (J, x) and g in G, the space (J, xg): the same matrix with the point moved by g. -/
def move : Space E n s where
  J := V.J
  x := V.x * g.toUnitary.1
  gram_point := gram_mul_of_gram_eq V.gram_point g.toUnitary.2

attribute [simps J] signedSpace sum reindex neg move

end Space

end New

end SpaceOperations

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

section Levels

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Valued _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {w : FinPlace E} {a b : 𝓞 E}

/-! ### Reduction of GL_n and divisibility in the integral finite adeles -/

/-- Entrywise application of a surjective local ring homomorphism gives a surjective map on
GL_n. -/
lemma GL_map_surjective (f : R →+* S) [IsLocalHom f] (hf : Surjective f) :
    Surjective (GeneralLinearGroup.map (n := n) f) := by
  -- The entrywise map on matrices is surjective, and local because `f` commutes with `det`.
  refine surjective_units_map_of_local_ringHom _ hf.comp_left.comp_left ⟨fun M hM ↦ ?_⟩
  rw [isUnit_iff_isUnit_det, ← f.map_det] at hM
  exact (isUnit_iff_isUnit_det M).2 ((isUnit_map_iff f M.det).1 hM)

/-- The reduction homomorphism from GL_n(O_w) to GL_n of the residue field at w. -/
def reduceGL : intGL n (Valued.v (R := LocField w)).integer →* GL n (ResField w) :=
  intGL.map (n := n) (O := v.integer) (S := ResField w) (residue (LocInt w))

/-- Reduction GL_n(O_w) → GL_n(k_w) to the residue field k_w at the place w is surjective. -/
lemma reduceGL_surjective : Surjective (reduceGL (n := n) (w := w)) := fun s ↦ by
  obtain ⟨g, rfl⟩ := GL_map_surjective (residue (LocInt w)) residue_surjective s
  -- The matrix `g`, read in GL_n(E_w), is integral, and its reduction is by definition that of `g`.
  exact ⟨⟨GeneralLinearGroup.map (LocInt w).subtype g, g, rfl⟩, rfl⟩

variable [IsCMField E] (n a) {f : Ô E →+* S}

/-- The entries of the image of g ∈ K₀ = `stdLevel E n` under `stdLevel.map n f` are the images
under f of the entries of g. -/
@[simp]
lemma stdLevel.map_apply (g : stdLevel E n) (i j : n) :
    map n f g i j = f ⟨g.val.val.val i j, mem_stdLevel.mp g.2 i j⟩ := rfl

/-! ### Principal levels -/

variable {n a}

/-! ### Reduction of an element with given component -/

/-- If the component at w of k ∈ K₀ is the integral matrix t, the reduction of k at w is t modulo
w. -/
lemma stdLevel.reduceAt_eq_of_atPlace {k : stdLevel E n} {t : GL n (LocInt w)}
    (h_atPlace : k.val.atPlace w = GeneralLinearGroup.map (LocInt w).subtype t) :
    reduceAt w k = GeneralLinearGroup.map (residue (LocInt w)) t := by
  -- Both sides are `reduceGL` of integral matrices with the same image in GL_n(E_w).
  have h_comp : (⟨k.val.atPlace w, t, h_atPlace.symm⟩ : intGL n (v (R := LocField w)).integer) =
      ⟨GeneralLinearGroup.map (LocInt w).subtype t, t, rfl⟩ := Subtype.ext h_atPlace
  exact congrArg reduceGL h_comp

/-- An element of K₀ with component 1 at w reduces to 1 modulo w. -/
lemma stdLevel.reduceAt_eq_one_of_atPlace {k : stdLevel E n} (h_atPlace : k.val.atPlace w = 1) :
    reduceAt w k = 1 := by
  simpa using reduceAt_eq_of_atPlace (t := 1) (by simpa using h_atPlace)

end Levels

/-! ### Levels cut out by reductions at a family of places -/

section LevelsAtPlaces

open _root_.Function _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] {a : 𝓞 E}
  [IsCMField E]
variable {w : ι → FinPlace E} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))}

/-- The family w of finite places of the CM field E is injective and no w j is the conjugate of
any w i; in particular no w i is its own conjugate. -/
class IsConjApart (w : ι → FinPlace E) : Prop where
  /-- The places of the family are pairwise distinct. -/
  injective : w.Injective
  /-- The conjugate of a place of the family is never a place of the family. -/
  star_ne (i j : ι) : star (w i) ≠ w j

/-- The homomorphism from K₀ to ∏_i GL_n(k_{w_i}) given by reduction modulo each place of the
family w_i. -/
def stdLevel.reduceFamily (w : ι → FinPlace E) : stdLevel E n →* ∀ i : ι, GL n (ResField (w i)) :=
  MonoidHom.pi fun i ↦ reduceAt (w i)

/-- A level K, that is an open subgroup of G_f inside K₀, has finite index in the compact group
K₀. -/
@[simp]
lemma relIndex_ne_zero_of_isLevel (K : Subgroup (Gf E n)) [IsLevel K] :
    K.relIndex (stdLevel E n) ≠ 0 :=
  isCompact_stdLevel.relIndex_ne_zero IsLevel.isOpen

/-- For distinct places `w i`, none conjugate to a `w j` (`IsConjApart w`, whose field `star_ne`
says that `w i` is split), a matrix `k` in `localIntGL n (w i)` = GL_n(O_{w i}) put at the split
place `w i` by `New.ofSplitPlace` reduces to `reduceGL k`, the reduction of `k` modulo `w i`, at
`w i` and to `1` at the other places of the family. -/
lemma reduceFamily_ofSplitPlace [Finite ι] [IsConjApart w] [DecidableEq ι] (i : ι)
    (k : localIntGL n (w i)) :
    reduceFamily w ⟨ofSplitPlace (IsConjApart.star_ne (w := w) i i) k, by simp⟩ =
      Pi.mulSingle i (reduceGL k) := by
  refine eq_update_iff.2 ⟨reduceAt_eq_of_atPlace (atPlace_ofSplitPlace ..), fun j hj ↦ ?_⟩
  -- For `j ≠ i` the place `w j` is neither `w i` nor its conjugate.
  exact reduceAt_eq_one_of_atPlace
    (atPlace_ofSplitPlace_of_ne _ _ (IsConjApart.injective.ne hj) (IsConjApart.star_ne j i))

/-- For finitely many distinct places w_i, none conjugate to a w_j, every family s of matrices in
GL_n(k_{w_i}) is the reduction of some k in K₀ with component 1 away from the w_i and their
conjugates. -/
lemma exists_reduceFamily_eq [Finite ι] [IsConjApart w] (s : ∀ i : ι, GL n (ResField (w i))) :
    ∃ k : stdLevel E n, k.val ∈ supportedOn n (Set.range w) ∧ reduceFamily w k = s := by
  classical
  -- It suffices to lift an element with a single nontrivial component `s i`.
  refine (((supportedOn n (.range w)).subgroupOf (stdLevel E n)).map
    (reduceFamily w)).pi_mem_of_mulSingle_mem s fun i ↦ ?_
  -- Lift `s i` to `GL_n(O_w)` and place the lift at the split place `w i`; it is then supported
  -- on `{w i, star (w i)}`, that is, has component `1` at all other places.
  obtain ⟨k, hk⟩ : ∃ k : localIntGL n (w i), reduceGL k = s i := reduceGL_surjective (s i)
  let g : stdLevel E n := ⟨ofSplitPlace (IsConjApart.star_ne (w := w) i i) k, by simp⟩
  have hg_supp : g.val ∈ supportedOn n (Set.range w) :=
    mem_supportedOn.2 fun u hu hu_star ↦
      atPlace_ofSplitPlace_of_ne _ _ (fun h_eq ↦ hu ⟨i, h_eq.symm⟩)
        (fun h_eq ↦ hu_star ⟨i, h_eq.symm⟩)
  have hg : reduceFamily w g = Pi.mulSingle i (s i) := by rw [reduceFamily_ofSplitPlace i k, hk]
  exact ⟨g, hg_supp, hg⟩

end LevelsAtPlaces

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

section CongruenceLevel

open _root_.GRHReadable.Nat _root_.Nat _root_.Circle _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  {a b : 𝓞 E} {ι : Type*} [Fintype ι] {w : ι → FinPlace E}

/-- If an ideal I of Ô contracts to the ideal J of 𝓞_E and J contains a nonzero element a, then
𝓞_E/J → Ô/I is bijective. -/
lemma bijective_quot_Ô (ha_ne : a ≠ 0) {I : Ideal (Ô E)} {J : Ideal (𝓞 E)}
    (hJ : Ideal.comap (algebraMap (𝓞 E) (Ô E)) I = J) (ha : a ∈ J) :
    Function.Bijective (quotientMap I (algebraMap (𝓞 E) (Ô E)) hJ.ge) := by
  refine ⟨quotientMap_injective' hJ.le, Quot.ind fun x ↦ ?_⟩
  -- Every `x ∈ Ô` is congruent to an integer `b` modulo `a`, hence modulo `I`.
  obtain ⟨b, hb⟩ := exists_dvd_algebraMap_sub ha_ne x
  exact ⟨b, SModEq.sub_mem.2 (mem_of_dvd _ hb (hJ.ge ha))⟩

/-- An ideal I of Ô that contains a nonzero element a of 𝓞_E is generated by its contraction to
𝓞_E. -/
lemma map_under_Ô (ha_ne : a ≠ 0) {I : Ideal (Ô E)} (hI : algebraMap (𝓞 E) (Ô E) a ∈ I) :
    (under (𝓞 E) I).map (algebraMap (𝓞 E) (Ô E)) = I := by
  refine map_comap_le.antisymm fun x hx ↦ ?_
  -- Write `x = b - (b - x)` with `b` an integer and `a ∣ b - x`; then `b ∈ I`, as `x, a ∈ I`.
  obtain ⟨b, h_dvd⟩ := exists_dvd_algebraMap_sub ha_ne x
  have hb : b ∈ under (𝓞 E) I := by simpa using add_mem (mem_of_dvd _ h_dvd hI) hx
  simpa using Ideal.sub_mem _ (mem_map_of_mem _ hb) (mem_of_dvd _ h_dvd (mem_map_of_mem _ hI))

end CongruenceLevel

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

/-- For finitely many distinct places w_i, none conjugate to another or itself, a chosen element
of K₀ supported at the w_i and their conjugates whose reductions modulo the w_i are s. -/
@[local grind]
noncomputable def liftResidue : stdLevel E n := (exists_reduceFamily_eq s).choose

@[local simp]
lemma reduceFamily_liftResidue : stdLevel.reduceFamily w (liftResidue s) = s :=
  (exists_reduceFamily_eq s).choose_spec.2

end FiniteGroupAction

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermiteForm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for a valuation domain
`A` with `R = ⊤`. For a field with a valuation into `ℤᵐ⁰`, we bound the entries of matrix products
and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

/-!
## Integral invertible matrices

A fact on matrices over a field `F` with a valuation `v` into `ℤᵐ⁰`, written multiplicatively
(`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in `GL_n(𝒪[F])`.
-/

section ValuedMatrix

open _root_.Valued _root_.WithZero

/-- Over a field F with a valuation v into ℤᵐ⁰, an invertible matrix g lies in GL_n(𝒪_F) if and
only if all its entries have valuation at most 1 and v(det g) = 1. -/
lemma New.mem_intGL_iff_det {n F : Type*} [Field F] [Valued F ℤᵐ⁰] [Fintype n] [DecidableEq n]
    {g : GL n F} :
    g ∈ intGL n 𝒪[F] ↔ (∀ a b : n, v (g a b) ≤ 1) ∧ v g.val.det = 1 := by
  have unit_iff (A : Matrix n n 𝒪[F]) : IsUnit A.det ↔ v (𝒪[F].subtype.mapMatrix A).det = 1 := by
    rw [← 𝒪[F].subtype.map_det]
    exact (Valuation.integer.integers v).isUnit_iff_valuation_eq_one
  refine ⟨?_, fun ⟨h_int, h_det⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun a b ↦ (u a b).prop, (unit_iff u.1).1 ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit)⟩
  · let A : Matrix n n 𝒪[F] := fun a b ↦ ⟨g a b, h_int a b⟩
    exact ⟨.mk'' A ((unit_iff A).2 h_det), Units.ext rfl⟩

end ValuedMatrix
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PartnerAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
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

/-- A square matrix is invertible if its image under a local ring homomorphism is invertible. -/
lemma New.isUnit_of_mapMatrix {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {S : Type*}
    [CommRing S] (f : R →+* S) [IsLocalHom f] {M : Matrix n n R}
    (h_map : IsUnit (f.mapMatrix M)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det] at h_map ⊢
  exact isUnit_of_map_unit f M.det (by rwa [f.map_det])

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram matrix of a space is invertible and hermitian; group elements from isometries

Let `E` be a number field and `s : n → ℤˣ` a family of signs. The standard form `New.stdForm E s`
is its own inverse. It is hermitian when `E` has a CM type (`CMType E`), and then the Gram matrix
of a space is invertible and hermitian. For a CM field, matrices that preserve the standard form
give elements of the adelic unitary group.

## Notation

* `New.𝔸 E`: the adeles of `E`, with the diagonal embedding `New.toAdele : E →+* 𝔸 E`, given at
  the infinite places by the chosen CM type of `E`.
* `New.stdForm E s`: the diagonal adelic matrix with the signs `s` at the infinite places and `1`
  at the finite places.
* `New.Space E n s`: a matrix `J` over `E` with an invertible adelic matrix `x` such that
  `xᴴ * J.map toAdele * x` is `New.stdForm E s`.
* `New.G E s`: the adelic unitary group of the standard form; `New.G.adeleMatrix` is the matrix of
  an element.

## Main definitions and results

* `New.Space.isUnit_J`, `New.Space.isHermitian_J`: `J` is invertible and hermitian.
* `New.G.ofMatrix`: the group element given by a matrix that preserves the standard form.
-/

section SpaceGram

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New
section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- The standard form `stdForm E s`, which is diagonal with the signs `s` at the infinite places
and `1` at the finite places, is its own inverse. -/
@[simp]
lemma stdForm_mul_self : stdForm E s * stdForm E s = 1 := by
  simp [stdForm, funext_iff, ← Int.cast_mul]

omit [Fintype n] in
@[simp]
lemma stdForm_one : stdForm E (1 : n → ℤˣ) = 1 := by
  rw [stdForm, ← diagonal_one, diagonal_eq_diagonal_iff]
  intro i
  ext <;> simp

@[simp]
lemma isUnit_stdForm : IsUnit (stdForm E s) := .of_mul_eq_one _ stdForm_mul_self

end

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

omit [Fintype n] in
/-- The standard form `stdForm E s`, a diagonal matrix with the signs `s` at the infinite places
and `1` at the finite places, is hermitian. -/
@[simp]
lemma conjTranspose_stdForm : (stdForm E s)ᴴ = stdForm E s := by
  rw [stdForm, diagonal_conjTranspose, diagonal_eq_diagonal_iff]
  intro i
  ext <;> simp

/-- The diagonal embedding `toAdele` of `E` in its adeles, given at the infinite places by the CM
type, commutes with the conjugate transpose of matrices. -/
@[simp]
lemma conjTranspose_map_toAdele {m k : Type*} (a : Matrix m k E) :
    (a.map toAdele)ᴴ = aᴴ.map toAdele := by
  exact (conjTranspose_map _ fun x ↦ (star_toAdele x).symm).symm

namespace Space
/-- A space `V` is a matrix `J` over `E` with an invertible adelic matrix `x` such that
`xᴴ J x = S`, where `S = stdForm E s` is the diagonal matrix of signs and `toAdele` maps `E` to
its adeles. Over the adeles `J = (x⁻¹)ᴴ S x⁻¹`. -/
lemma map_J (V : Space E n s) : V.J.map toAdele = V.x⁻¹.valᴴ * stdForm E s * V.x⁻¹.val :=
  (gram_inv_of_gram_eq V.gram_point).symm

@[simp]
lemma isUnit_J (V : Space E n s) : IsUnit V.J := by
  have h_adelic : IsUnit (toAdele.mapMatrix V.J) := by simp [map_J]
  exact isUnit_of_mapMatrix toAdele h_adelic

end Space

end New

end SpaceGram

namespace New

open scoped _root_.GRHReadable.Matrix _root_.Matrix

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- The element of the adelic unitary group `G E s` given by an adelic matrix `m` with
`mᴴ S m = S`, where `S` is the standard form `stdForm E s`. -/
noncomputable def G.ofMatrix (m : Matrix n n (𝔸 E)) (h : mᴴ * stdForm E s * m = stdForm E s) :
    G E s :=
  toUnitary.symm (U.of isUnit_stdForm m h)

/-- For a CM field `E` and signs `s` indexed by a finite type `n`, let `S = stdForm E s` be the
diagonal adelic matrix with the signs `s` at the infinite places and `1` at the finite places. If an
adelic matrix `m` satisfies `mᴴ S m = S`, the element `G.ofMatrix m h` of the adelic unitary group
`G E s` of `S` has matrix `m`. -/
@[simp]
lemma G.adeleMatrix_ofMatrix (m : Matrix n n (𝔸 E)) (h : mᴴ * stdForm E s * m = stdForm E s) :
    (ofMatrix m h).adeleMatrix = m := rfl

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

namespace New

variable (E : Type*) [Field E] [CMType E]
  (G : Type*) [Monoid G] [TopologicalSpace G]

variable {E}
  {R : Type*} [CommMonoid R] [StarMul R] [TopologicalSpace R] [ContinuousMul R] [ContinuousStar R]

/-- The value of the Hecke character χ at the local idele given by the chosen uniformiser at the
finite place w. -/
def HeckeChar.atUniformizer (χ : HeckeChar E) (w : FinPlace E) : ℂ :=
  (χ.finPart (locIdele w (uniformizer w))).val

end New

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilData
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting characters, Weil data, and the adelic Heisenberg cocycle and vacuum

On a CM field `E` with CM type `Φ` (`New.CMType`; `Φ w` is the embedding τ : E → ℂ chosen at the
infinite place w), this file fixes the arithmetic data that determine the Weil representation. From
these data the file builds the adelic Heisenberg bicharacter and the vacuum function on `𝔸^n`, the
two ingredients of the adelic Weil representation.

## Main definitions and results

* `New.SplittingChar`: a splitting character `υ`, a unitary Hecke character with prescribed values
  on ideles whose finite part is a unit.
* `New.WeilData`: `υ` together with a purely imaginary `ȷ ∈ E`, which turns the hermitian form into
  a Heisenberg cocycle, and a finite idele `α`, which scales the vacuum lattice.
* `New.WeilData.scaleIdele`: the idele with finite part `α` that normalises the real coordinates.
* `New.adelicHeisenberg`: the bicharacter β(x, y) = ψ(½ȷ y*Sx), where S is `New.stdForm`, the
  diagonal form with signs `s` at the infinite places and 1 at the finite ones.
* `New.vacuumFn`: the vacuum, a Gaussian at the infinite places times a function of modulus one on
  the lattice αÔ^n of finite vectors (zero off the lattice). It does not depend on `s`.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the finite adeles:
  the adele ring of E when E is totally complex.
* `New.ψf`: The standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Heisenberg`: A continuous function β on W × W, W a topological abelian group, with values of
  modulus one, multiplicative in each variable, and β(x,x) = 1.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` and `Lib.ClassField.Global.CMSplittingCharacters` for
sources.
-/

noncomputable section

namespace New

/-!
## Splitting characters and Weil data

`New.Ô E` is the ring of integral finite adeles.
-/

section WeilData

open _root_.MulEquiv _root_.NumberField _root_.Valued

variable (E : Type*) [Field E] [CMType E]

/-- A splitting character: a unitary Hecke character `υ` of `E` with `υ x̄ = (υ x)⁻¹` that equals
`∏ x_τ / |x_τ|` (over the infinite places) when the finite part of the idele `x` is a unit of
`Ô`, that is, when the finite parts of `x` and of `x⁻¹` both lie in `Ô`. -/
class SplittingChar where
  /-- The unitary Hecke character υ of E. -/
  υ : HeckeChar E
  /-- If the finite part of the idele x is a unit of Ô, then υ(x) = ∏ x_τ / |x_τ| over the infinite
  places τ, where x_τ = `(x : 𝔸 E).fst τ` is the component of x at τ. -/
  υ_unit (x : (𝔸 E)ˣ) :
      x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units →
        υ.1 x = ∏ w : InfinitePlace E, (x : 𝔸 E).fst w / ‖(x : 𝔸 E).fst w‖
  /-- Complex conjugation inverts υ: υ(x̄) = υ(x)⁻¹. -/
  υ_star (x : (𝔸 E)ˣ) : υ.1 (star x) = (υ.1 x)⁻¹

/-- Weil data on E, which contains a primitive 5040th root of unity (`New.HasPrimitiveRoot5040`;
then E/E⁺ is unramified at the finite places): ȷ = −ȷ̄ in E with Im τȷ > 0 and (1 − ȷ⁻¹)/2 integral,
a finite idele α making Ô self-dual for the pairing (z, u) ↦ ψ_f(ȷαᾱzu) of finite adeles z, u, and a
splitting character υ equal to −1 at uniformisers of places w = w̄. -/
class WeilData extends HasPrimitiveRoot5040 E, SplittingChar E where
  /-- The element ȷ of E. -/
  j : E
  /-- ȷ is purely imaginary: its conjugate is −ȷ. -/
  star_j : star j = -j
  /-- ȷ has positive imaginary part under each embedding of the CM type. -/
  im_pos (w : InfinitePlace E) : 0 < (Φ w j).im
  /-- The finite idele α of E. -/
  α : (𝔸f E)ˣ
  /-- At every finite place w, the order of ȷαᾱ is minus the order of the different of E. -/
  self_dual (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
      v ((algebraMap E (𝔸f E) j * α.1 * star α.1) w) =
        .exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)))
  /-- c₀ = (1 − ȷ⁻¹) / 2 is an algebraic integer. -/
  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)
  /-- At a finite place w fixed by conjugation, υ is −1 on the chosen uniformiser. -/
  υ_inert (w : FinPlace E) : star w = w → υ.atUniformizer w = -1

namespace WeilData

attribute [simp] star_j

export SplittingChar (υ υ_unit υ_star)

/-- The idele whose component at each infinite place τ is (2π Im τȷ)^(-1/2) and whose finite
part is α. -/
@[simps! -isSimp val_fst val_snd]
noncomputable def scaleIdele [WeilData E] : (𝔸 E)ˣ :=
  prodUnits.symm
    (piUnits.symm fun w ↦
        Units.mk0 ↑(√(2 * Real.pi * (Φ w j).im))⁻¹ (mod_cast by positivity [im_pos w]),
      α)

variable {E} [WeilData E]

/-- The element c₀ = (1 − ȷ⁻¹)/2 of E, ȷ from the Weil data; it is an algebraic integer with
c₀ + c̄₀ = 1. -/
def traceOne : E := (1 - j⁻¹) / 2

/-- The element ȷ of the Weil data is nonzero, since Im τȷ > 0 at every infinite place τ. -/
@[grind .]
lemma j_ne_zero : (j : E) ≠ 0 := by
  intro hj
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  simpa [hj] using im_pos w

end WeilData

end WeilData

/-!
## The adelic vacuum function and the Heisenberg cocycle

The purely imaginary ȷ (written `j`), the finite idele α and c₀ = (1 − ȷ⁻¹)/2 (written `traceOne`)
come from `New.WeilData`. ψ is `New.stdAddChar`, the standard additive character of the adeles. An
adele `x` is a pair: `x.1` is the family of its infinite components, `x.2` its finite part.
-/

section AdelicHeisenberg

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Real _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

open scoped _root_.Classical in
/-- The vacuum on adelic vectors: exp(−π ∑_{i,τ} Im(τȷ)|x_{i,τ}|²) times ψ_f(½c₀ȷ x_f*x_f) if
the finite part x_f lies in αÔ^n, and 0 otherwise. -/
def vacuumFn (x : n → 𝔸 E) : ℂ :=
  Real.exp (-∑ i : n, ∑ w : InfinitePlace E, π * (Φ w j).im * ‖(x i).1 w‖ ^ 2) *
    if ∀ i : n, α⁻¹.1 * (x i).2 ∈ Ô E then
      (ψf E ((traceOne * j / 2 : E) * ∑ i : n, star (x i).2 * (x i).2)).1
    else
      0

variable (E)

/-- The Heisenberg datum on adelic n-space with bicharacter β(x,y)=ψ(½ȷ h(y,x)), h being the
hermitian form with matrix `New.stdForm E s`; `toAdele` is the embedding of E in the adeles
`𝔸 E`. -/
def adelicHeisenberg : Heisenberg (n → 𝔸 E) where
  β x y := stdAddChar E (toAdele (j / 2) * star y ⬝ᵥ stdForm E s *ᵥ x)
  add_left := by simp [mul_add, AddChar.map_add_eq_mul, mulVec_add]
  add_right := by simp [mul_add, AddChar.map_add_eq_mul]
  self_eq_one x := by
    -- by `stdAddChar_inv_two_mul_add_star`, `stdAddChar` sees only `a + star a` of its argument
    -- `a`, and this vanishes here since `star j = -j` and the form is Hermitian
    rw [← stdAddChar_inv_two_mul_add_star]
    simp [neg_div, ← star_dotProduct, star_mulVec_dotProduct]
  norm_eq_one := by simp [Circle.norm_coe]
  cont := Continuous.subtype_val (by fun_prop)

end AdelicHeisenberg

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.LocalFactors
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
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

section

variable {E : Type*} [Field E] [NumberField E]

/-- For a nonzero ideal `I` of `𝓞 E` there is a finite idele `t` whose order at every finite place
`w` is the multiplicity of `w` in `I` and which is `1` at the places not dividing `I`. -/
lemma exists_idele_v_eq_exp_neg_multiplicity {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ t : (𝔸f E)ˣ,
      (∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) ∧
      ∀ w : HeightOneSpectrum (𝓞 E), ¬I ≤ w.asIdeal → t.val w = 1 := by
  obtain ⟨t, ht⟩ := exists_idele_eq_uniformizer_zpow (fun w ↦ -multiplicity w.asIdeal I)
    ((finite_factors hI).subset fun w hw ↦ dvd_of_multiplicity_pos (by simp_all [pos_iff_ne_zero]))
  refine ⟨t, fun w ↦ by simp [ht], fun w hw ↦ ?_⟩
  have h_zero : multiplicity w.asIdeal I = 0 :=
    Nat.eq_zero_of_not_pos fun h ↦ hw (dvd_iff_le.1 (dvd_of_multiplicity_pos h))
  simp [ht, h_zero]

/-- Let `I` be a nonzero ideal of `𝓞 E` and `t` an integral finite adele whose order at every finite
place `w` is the multiplicity of `w` in `I`. Then the ideal `t Ô` of the ring `Ô` of integral finite
adeles contracts to `I`. -/
lemma under_span_singleton_of_v_eq {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) {t : Ô E}
    (ht : ∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) :
    (span {t}).under (𝓞 E) = I := by
  -- An integer lies in `t Ô` iff it lies in `w ^ multiplicity w I` for all `w`, that is, in `I`.
  refine .trans (ext fun c ↦ ?_) (iInf_maxPowDividing_eq hI)
  calc c ∈ (span {t}).under (𝓞 E)
    _ ↔ ∀ w : HeightOneSpectrum (𝓞 E), w.intValuation c ≤ .exp (-multiplicity w.asIdeal I) := by
      simp [ht, Subtype.ext_iff, exists_eq_mul_iff_v_le, valuation_of_algebraMap,
        mem_span_singleton, dvd_def]
    _ ↔ c ∈ ⨅ w : HeightOneSpectrum (𝓞 E), w.maxPowDividing I := by
      simp [hI, maxPowDividing_eq_pow_multiplicity, ← intValuation_le_pow_iff_mem]

/-- Let `Ô` be the ring of integral finite adeles and `y` a finite adele. If the ideal `I` of `𝓞 E`
generates the principal ideal `t Ô` of `Ô`, then `I y ⊆ Ô` if and only if `t y ∈ Ô`. -/
lemma forall_smul_mem_Ô_iff_of_map_eq_span {I : Ideal (𝓞 E)} {t : 𝔸f E} (ht_mem : t ∈ Ô E)
    (ht : I.map (algebraMap (𝓞 E) (Ô E)) = span {⟨t, ht_mem⟩}) (y : 𝔸f E) :
    (∀ c ∈ I, c • y ∈ Ô E) ↔ t * y ∈ Ô E := by
  -- The `c` in `Ô` with `c y ∈ Ô` form an ideal `J`; it contains `I` iff it contains `I Ô = t Ô`.
  let J : Ideal (Ô E) :=
    { carrier := {c : Ô E | c.val * y ∈ Ô E}
      add_mem' := fun ha hb ↦ by simpa [add_mul] using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by simpa [mul_assoc] using mul_mem c.prop hx }
  calc (∀ c ∈ I, c • y ∈ Ô E) ↔ I ≤ J.comap (algebraMap (𝓞 E) (Ô E)) := by
        simp only [Algebra.smul_def]
        rfl -- by definition of `J` and `comap`
    _ ↔ span {⟨t, ht_mem⟩} ≤ J := by rw [← map_le_iff_le_comap, ht]
    _ ↔ t * y ∈ Ô E := by simp [J]

/-- A nonzero ideal `I` of `𝓞 E` becomes principal in the ring `Ô` of integral finite adeles
(a subring of the finite adeles `𝔸f E`), and `Ô / I Ô = 𝓞 / I`. There is a ring
map `ρ : Ô → 𝓞 / I` that (a) extends the reduction modulo `I` and (b) has kernel `I Ô`, and a
finite idele `t` that (c) is integral, is `1` at the places not dividing `I` and generates the
kernel, and (d) has order `ord_w I` at every `w`; (e) for a finite adele `y`, `I y ⊆ Ô` if and
only if `t y ∈ Ô`. -/
lemma exists_reduction_and_idele_generator {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ ρ : Ô E →+* 𝓞 E ⧸ I,
      (∀ a : 𝓞 E, ρ (algebraMap (𝓞 E) (Ô E) a) = a) ∧
      (∀ {x : Ô E}, ρ x = 0 ↔ x ∈ I.map (algebraMap (𝓞 E) (Ô E))) ∧
      ∃ t : (𝔸f E)ˣ,
        (t.val ∈ Ô E ∧
         (∀ w : HeightOneSpectrum (𝓞 E), ¬I ≤ w.asIdeal → t.val w = 1) ∧
         ∀ x : Ô E, ρ x = 0 ↔ t⁻¹.val * x ∈ Ô E) ∧
        (∀ w : HeightOneSpectrum (𝓞 E), v (t.val w) = .exp (-multiplicity w.asIdeal I)) ∧
        ∀ y : 𝔸f E, (∀ c ∈ I, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E := by
  -- The ideal `T = t Ô` contracts to `I`, so `I Ô = T` and `𝓞 / I → Ô / T` is bijective; `ρ` is
  -- the reduction modulo `T` followed by the inverse.
  obtain ⟨t, h_val, h_one⟩ := exists_idele_v_eq_exp_neg_multiplicity hI
  obtain ⟨a, ha_mem, ha_ne⟩ := I.ne_bot_iff.1 hI
  have h_int : t.val ∈ Ô E := by simp [mem_Ô, h_val, ← log_le_log]
  let T : Ideal (Ô E) := span {⟨t, h_int⟩}
  have h_under : T.under (𝓞 E) = I := under_span_singleton_of_v_eq (t := ⟨t, h_int⟩) hI h_val
  have h_map : I.map (algebraMap (𝓞 E) (Ô E)) = T := by
    rw [← map_under_Ô (I := T) ha_ne (h_under.ge ha_mem), h_under]
  let e : (𝓞 E ⧸ I) ≃+* Ô E ⧸ T := ofBijective _ (bijective_quot_Ô ha_ne h_under ha_mem)
  have h_extends (c : 𝓞 E) : e.symm (mk T (algebraMap (𝓞 E) (Ô E) c)) = mk I c := by
    simp [e, symm_apply_eq]
  have h_ker {x : Ô E} : e.symm (mk T x) = 0 ↔ x ∈ T := by simp [eq_zero_iff_mem]
  have h_mem_T (x : Ô E) : x ∈ T ↔ t⁻¹.val * x ∈ Ô E := by
    simp [T, Subtype.ext_iff, ← t.inv_mul_eq_iff_eq_mul, mem_span_singleton, dvd_def]
  exact ⟨e.symm.toRingHom.comp (mk T), h_extends, h_ker.trans (by rw [h_map]), t,
    ⟨h_int, h_one, fun x ↦ h_ker.trans (h_mem_T x)⟩, h_val,
    forall_smul_mem_Ô_iff_of_map_eq_span h_int h_map⟩

end

variable {E : Type*} [Field E] [CMType E] [SplittingChar E]

/-- Let υ be the splitting character. If an idele x and a finite idele y have the same valuation at
every finite place, then υ(x) is υ(y) times the product of x_τ/|x_τ| over the infinite places τ.
Here y is read as an idele with component 1 at the infinite places. -/
lemma upsilon_eq_prod_mul_of_v_eq {x : (𝔸 E)ˣ} (y : (𝔸f E)ˣ)
    (h_val : ∀ w : HeightOneSpectrum (𝓞 E), v (x.val.2 w) = v (y.val w)) :
    υ.val x = (∏ τ : InfinitePlace E, x.val.1 τ / ‖x.val.1 τ‖) * υ.val (finIdeleIncl y) := by
  -- The idele `x / y` has the infinite part of `x`, and its finite part has valuation `1`
  -- everywhere (`idelesUnitOff ∅`), so it is a unit of `Ô`; `υ_unit` gives the value of `υ`.
  let z : (𝔸 E)ˣ := x * finIdeleIncl y⁻¹
  have h_mem : z.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ idelesUnitOff ∅ := by
    -- by `h_val` the valuations of `x` and `y` cancel at every place
    simpa [z, idelesUnitOff, Units.ext_iff, field] using! h_val
  simpa [z, mul_inv_eq_iff_eq_mul₀] using υ_unit z (idelesUnitOff_empty.le h_mem)

end New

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

/-! ### Semilocal fields and their characters -/

/-- Conditions met by a finite product of non-archimedean local fields: a locally compact ring with
Haar measure, compact open subring O of volume one, an element ϖ of O that is invertible in F and
topologically nilpotent, and `New.IsValuationPair O`. -/
class SemilocalField (F : Type*) extends CommRing F, TopologicalSpace F, MeasureSpace F,
  IsTopologicalRing F, PolishSpace F, LocallyCompactSpace F, BorelSpace F,
  volume.IsAddHaarMeasure where
  /-- The ring of integers. -/
  O : Subring F
  /-- The element called the uniformiser: a unit of `F`, only required to be integral and
  topologically nilpotent. -/
  ϖ : Fˣ
  /-- The uniformiser is integral. -/
  ϖ_mem : ↑ϖ ∈ O
  /-- The ring of integers is compact. -/
  isCompact_O : IsCompact (O : Set F)
  /-- The Haar measure gives the ring of integers volume one. -/
  volume_O : volume O = 1
  /-- The ring of integers is open. -/
  isOpen_O : _root_.IsOpen O.carrier
  /-- The powers of the uniformiser tend to zero. -/
  isTopologicallyNilpotent_ϖ : IsTopologicallyNilpotent ϖ.1
  /-- As in a product of valuation rings, for `a, b` in `F` there is an idempotent `e` of `O` such
  that `a` and `b` are `O`-multiples of `(1 - e) a + e b`. -/
  isValuationPair : IsValuationPair O

variable {F : Type} [V : SemilocalField F] (χ : MulChar F ℂ)

open _root_.GRHReadable.New.SemilocalField

/-- x is a unit of the subring O. -/
@[simp]
abbrev IsIntegralUnit (x : F) : Prop := x ∈ O ∧ ∃ s ∈ O, s * x = 1

open scoped _root_.Classical in
/-- `χ⁻¹` on the units of `O`, zero elsewhere. -/
def invOnUnits (x : F) : ℂ := if IsIntegralUnit x then (χ x)⁻¹ else 0

/-- A finite residue ring O/ϖO with the reduction π from O onto it, and a primitive character η
(`New.Exchange.IsPrimitiveMulChar`) of it such that η ∘ π is χ⁻¹ on the units of O and 0 on the rest
of O. -/
class TameLocalChar where
  /-- The residue ring `O / ϖ`. -/
  ResidueRing : Type
  /-- The ring structure of the residue ring. -/
  [commRing : CommRing ResidueRing]
  /-- The residue ring is finite. -/
  [finite : Finite ResidueRing]
  /-- The reduction `π` from `O` to the residue ring. -/
  reduction : V.O →+* ResidueRing
  /-- The character `η` of the residue ring through which `χ⁻¹` factors on the units of `O`. -/
  resChar : MulChar ResidueRing ℂ
  /-- The reduction is surjective with kernel `ϖ O`. -/
  reduction_surjective_and_eq_zero_iff : Function.Surjective reduction ∧ ∀ x : O,
    reduction x = 0 ↔ ϖ⁻¹.1 * x.1 ∈ O
  /-- `η` is primitive, and `η ∘ π` is `χ⁻¹` on the units of `O` and zero on the rest of `O`. -/
  isPrimitive_resChar_and_invOnUnits_eq :
      Exchange.IsPrimitiveMulChar resChar ∧ ∀ x : O, invOnUnits χ x.1 = resChar (reduction x)

attribute [instance] TameLocalChar.commRing
attribute [instance_reducible] TameLocalChar.commRing
attribute [instance] TameLocalChar.finite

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

/-- The product of the completions E_w over the places w in P. -/
abbrev LocProd : Type := ∀ w : P, LocField w.val

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.WeakApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

This file concerns the adelic unitary group `New.G E s = G_∞ × G_f` over a CM field `E` (hypothesis
`IsCMField E`; the discreteness instance and the `New.Space` results assume `CMType E` instead,
which makes `E` a CM field), together with the rational points of a hermitian space `V` with signs
`s`. When all signs are `1`, the finite parts of the rational points form a discrete subgroup of
`G_f`.

## Main definitions and results

* `New.G.isClosedEmbedding_adeleMatrix`: sending `g` to its adelic matrix is a closed embedding.
  Hence a map into the group is continuous when its matrix is (`New.G.continuous_iff`), and elements
  with the same matrix are equal (`New.G.ext_adeleMatrix`).
* An instance: for a space `W` whose signs are all `1`, the group `New.Space.Γf` of finite parts of
  the rational points is discrete in `G_f`.
* `New.Space.cayleyMap`: a map from all rational matrices to the rational points, through the Cayley
  transform of a rational skew matrix.
* `New.Space.eventually_tendsto_cayleyMap`: for all but finitely many parameters `c`, the image of
  `A` under this map tends to `g` at a given place as `A + e • B` (`A` rational, `B` adelic) tends
  to `V.toRatCoords g`, if the place kills the adeles `e` and `star e`.
* `New.Space.weak_approximation`: weak approximation. The consequence that a rational translate of a
  finite adelic point is integral above a prime is `New.exists_mul_mem_integralAbove`, in
  `Lib.Adelic.AutomorphicForms.PAdicGauge`.

Notions from other files:
* `New.G E s`: the adelic unitary group for the signs `s`; `New.G.adeleMatrix g` is the `n × n`
  matrix over the adeles of its element `g`.
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
* `New.Space.ratEmbed`, `New.Space.embFin`: `γ ↦ x⁻¹ γ x` from the rational unitary group of `J` to
  `G`, and its finite part; their images are `New.Space.Γ` and `New.Space.Γf`.
* `New.Space.toRatCoords`: `g ↦ x g x⁻¹` from `G` to the adelic unitary group of `J`.

## Relation to the literature

Known result: weak approximation for unitary groups. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 7. Here a hermitian space comes with an adelic frame to a fixed
diagonal form, and this form is the identity at all finite places, so every space of one signature
shares one adelic group.
-/

/-! ## Closed embedding into matrices and discreteness of rational points -/

namespace New

open _root_.NumberField _root_.Topology _root_.GRHReadable.New.U

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- Sending an element of the adelic unitary group to its adelic matrix is a closed embedding. -/
lemma G.isClosedEmbedding_adeleMatrix : IsClosedEmbedding
  (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by
  -- `adeleMatrix` is `toUnitary` followed by the closed embedding of the unitary group of
  -- `stdForm E s` into matrices, so it suffices that `toUnitary` and its inverse are continuous.
  have h_emb : IsClosedEmbedding fun u : U (stdForm E s) ↦ (u.val : Matrix n n (𝔸 E)) :=
    U.isClosedEmbedding_coe isUnit_stdForm
  have h_symm : Continuous (toUnitary.symm : U (stdForm E s) → G E s) :=
    .prodMk (continuous_pi fun w ↦ continuous_map (continuous_apply w).fst')
      (continuous_map continuous_snd)
  exact h_emb.comp
    (toUnitary.left_inv.isClosedEmbedding h_symm (h_emb.continuous_iff.2 continuous_adeleMatrix))

/-- A map into the adelic unitary group is continuous if and only if its adelic matrix is. -/
lemma G.continuous_iff {X : Type*} [TopologicalSpace X] {f : X → G E s} :
    Continuous f ↔ Continuous fun x : X ↦ (f x).adeleMatrix :=
  isClosedEmbedding_adeleMatrix.continuous_iff

end New

/-!
## Weak approximation at infinity and finitely many finite places

Let `x` be the point of `V`. Then `V.toRatCoords g = x g x⁻¹` and `V.ratEmbed γ = x⁻¹ γ x`
translate between `New.G` and the unitary group of `V.J`.

The idea: let `γ = V.toRatCoords g` and take a rational `c` with `star c * c = 1` and `1 + c γ`
invertible at the given places. The Cayley transform of `c γ` is skew for `V.J`, rational skew
matrices `u` approach it, and the rational isometries `c⁻¹ (1 - u) (1 + u)⁻¹` approach `γ`; so
their images under `V.ratEmbed` approach `g`. The matrices `u` come from rational matrices that
approach `γ` (`New.Exchange.denseRange_rat_matrix_add`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The block diagonal embedding of the product of the adelic unitary groups for signs `s` and `t`
into the one for the concatenated signs is a closed embedding. -/
@[fun_prop]
lemma G.isClosedEmbedding_sum : IsClosedEmbedding (sum : G E s × G E t → G E (s ⊕ᵥ t)) := by
  -- Pass to matrices: there the map is `(A, B) ↦ fromBlocks A 0 0 B`, which is continuous
  -- with the continuous left inverse that extracts the two diagonal blocks.
  have h_blocks :
      IsClosedEmbedding fun M : Matrix n n (𝔸 E) × Matrix m m (𝔸 E) ↦ fromBlocks M.1 0 0 M.2 :=
    Function.LeftInverse.isClosedEmbedding (f := fun M ↦ (M.toBlocks₁₁, M.toBlocks₂₂))
      (fun M ↦ by simp) (by fun_prop [toBlocks₁₁, toBlocks₂₂]) (by fun_prop)
  simp only [← isClosedEmbedding_adeleMatrix.of_comp_iff, Function.comp_def, adeleMatrix_sum]
  exact h_blocks.comp (isClosedEmbedding_adeleMatrix.prodMap isClosedEmbedding_adeleMatrix)

/-- Relabelling the indices along a bijection that carries the signs `s` to `t` is continuous on
the adelic unitary groups. -/
@[fun_prop]
lemma G.continuous_reindex (e : n ≃ m) (h : s ∘ e.symm = t) :
    Continuous (reindex e h : G E s → G E t) := by
  simp only [continuous_iff, adeleMatrix_reindex]
  fun_prop

/-- The isomorphism of adelic unitary groups for signs `s` and `-s` that is the identity on
matrices is continuous. -/
@[fun_prop]
lemma G.continuous_neg : Continuous (neg : G E s → G E (-s)) :=
  continuous_iff.2 continuous_adeleMatrix

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

/-- Two spaces with the same signs and the same point are equal: the point determines the
matrix. -/
@[ext]
lemma ext {V V' : Space E n s} (h : V.x = V'.x) : V = V' := by
  -- `map_J` expresses the image of `J` over the adeles by the point alone.
  have hJ : V.J = V'.J := Matrix.map_injective toAdele.injective (by simp only [map_J, h])
  cases V
  congr

/-- `g` is a rational point of `V` (an element of `V.Γ`) if and only if all entries of the adelic
matrix `x g x⁻¹`, for the point `x` of `V`, are images of elements of `E` under the diagonal
embedding `toAdele` of `E` in its adeles. -/
@[local simp]
lemma mem_Gamma_iff_range {g : G E s} :
    g ∈ V.Γ ↔ ∀ i j : n, (V.x * g.adeleMatrix * V.x⁻¹) i j ∈ toAdele.range := by
  refine ⟨?_, fun h_rat ↦ ?_⟩
  · rintro ⟨γ, rfl⟩ i j
    have h_conj : V.x * (V.ratEmbed γ).adeleMatrix * V.x⁻¹ = γ.val.val.map toAdele := by
      simp [adeleMatrix_ratEmbed, mul_assoc]
    exact ⟨γ.val.val i j, by rw [h_conj, map_apply]⟩
  -- The entries give a rational matrix, which is unitary for `V.J` because `toAdele` is
  -- injective (`U.mem_range_map`).
  choose M hM using show ∀ i j : n, ∃ a : E,
    toAdele a = (V.x * g.adeleMatrix * V.x⁻¹) i j from h_rat
  have h_coords : (V.toRatCoords g).val.val = V.x * g.adeleMatrix * V.x⁻¹ := rfl
  have hM_map : (of M).map toAdele = (V.toRatCoords g).val.val := by
    rwa [h_coords, ← Matrix.ext_iff]
  obtain ⟨γ, -, hγ⟩ :=
    U.mem_range_map (by simp) (toAdele (E := E)).injective V.isUnit_J rfl hM_map
  exact ⟨γ, V.toRatCoords.symm_apply_eq.2 hγ⟩

/-! ### Sums, relabelling and moves -/

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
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

/-! ### The compact subgroup -/

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

/-- For signs ε and l=2λ, the reciprocal of the integral of |c_λ|² over U(diag ε) for the
measure `New.haarU`, which is the `volume` of that group. -/
def formalDegree : ℝ := (∫ g : USign ε, ‖l.dsCoeff g‖ ^ 2)⁻¹

/-- The complex function on U(diag ε) given by deg_λ times the complex conjugate of c_λ(g), for
l=2λ. -/
def dsKernel (g : USign ε) : ℂ := l.formalDegree * conj (l.dsCoeff g)

end HCParam

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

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
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-- The quotient ring O/aO. -/
abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

/-! ### Maps and monotonicity of relative lengths -/

/-! ### Length bounds over a discrete valuation ring -/

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteMultiplier
attribute [-instance] _root_.GRHReadable.New.Fock.isVacuum_realVac _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.measureSpaceU
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsSaturating end GRHReadable.New.IsSaturating
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-- Port shim: a rational number that is an algebraic integer in `ℂ` is an integer. -/
theorem portShim_int_of_isIntegral_ratCast {x : ℂ} (hx : IsIntegral ℤ x)
    (h : x ∈ Set.range ((↑) : ℚ → ℂ)) : ∃ k : ℤ, (k : ℂ) = x := by
  obtain ⟨q, rfl⟩ := h
  have hq : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℂ) (algebraMap ℚ ℂ).injective]
    rwa [eq_ratCast]
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨k, by rw [← hk]; simp⟩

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

section GaussSumSign

open _root_.GRHReadable.Finset _root_.Finset _root_.IsPrimitiveRoot

/-- Let `X` be a finite abelian group without `2`-torsion and `f : X → X` a map with
`f (f x) = -x`, so that off `0` the orbits of `f` have four points. Let `F : X → ℂ` be invariant
under `f`, with roots of unity as values, `F 0 = 1` and real sum. Let `r ≡ 1` modulo `4`. If
`‖c‖ = 1` and `c * r ^ a = (∑ x, F x) * r ^ b`, then `c = 1`: the sum is `1` plus `4` times an
algebraic integer, which rules out `c = -1`. -/
lemma New.eq_one_of_apply_apply_eq_neg {X : Type*} [AddCommGroup X] [Fintype X]
    (h_tors : ∀ x : X, -x = x → x = 0) {f : X → X} (h_sq : ∀ x : X, f (f x) = -x)
    {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x) (h_order : ∀ x : X, IsOfFinOrder (F x))
    (h_zero : F 0 = 1) (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD 4])
    {a b : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  classical
  -- As ∑F is real, c is real, so c = ±1. If c = -1, then r^b·z = -(r^a + r^b)/4 for
  -- z = (∑_{x ≠ 0} F x)/4. But z is an algebraic integer, so 4 ∣ r^a + r^b ≡ 2 mod 4.
  by_contra hne
  have pow_mod (n : ℕ) : r ^ n % 4 = 1 := by simpa using (hr.pow n).eq
  -- Conjugating `h_eq` replaces c by c̄ = c⁻¹ and fixes the rest, so c⁻¹ = c.
  have conj_eq : c⁻¹ * (r : ℂ) ^ a = (∑ x : X, F x) * (r : ℂ) ^ b := by
    simpa [star_mul', ← c.inv_eq_conj hc, h_real.star_eq, mul_comm] using congrArg star h_eq
  have r_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ by simp [h, Int.ModEq] at hr
  have inv_eq : c⁻¹ = c := mul_right_cancel₀ (pow_ne_zero a r_ne) (conj_eq.trans h_eq.symm)
  have c_sq : c * c = 1 := by
    rw [← inv_mul_cancel₀ (norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)), inv_eq]
  have c_neg : c = -1 := (mul_self_eq_one_iff.1 c_sq).resolve_left hne
  set z : ℂ := (∑ x ∈ univ.erase (0 : X), F x) / 4 with hz
  have sum_eq : ∑ x : X, F x = 1 + 4 * z := by
    rw [hz, ← add_sum_erase univ F (mem_univ 0), h_zero]
    ring
  have rational : r ^ b • z = ((r ^ a + r ^ b) / -4 : ℚ) := by
    rw [sum_eq, c_neg] at h_eq
    push_cast [zsmul_eq_mul]
    linear_combination (-1 / 4 : ℂ) * h_eq
  -- Off zero the orbits have four elements and F is constant on them: z is a sum of values of F.
  have integral : IsIntegral ℤ z := by
    let orbit (x : X) : Finset X := {x, f x, -x, -f x}
    rw [hz, sum_div, ← sum_fiberwise_of_maps_to fun _ ↦ mem_image_of_mem orbit]
    refine .sum _ (forall_mem_image.2 fun y hy ↦ ?_)
    have hy_ne : y ≠ 0 := ne_of_mem_erase hy
    -- The map `f` is odd and `orbit x` is the orbit `x`, `f x`, `f² x`, `f³ x` of `x` under `f`.
    have h_odd (x : X) : f (-x) = -f x := by rw [← h_sq x, h_sq (f x)]
    have orbit_map (x : X) : orbit (f x) = orbit x := by grind
    have orbit_neg (x : X) : orbit (-x) = orbit x := by rw [← h_sq, orbit_map, orbit_map]
    have f_zero : f 0 = 0 := h_tors _ (by rw [← h_odd, neg_zero])
    have hfy_ne : f y ≠ 0 := fun h ↦ hy_ne (by simpa [h, f_zero] using h_sq y)
    have fibre : {x ∈ univ.erase (0 : X) | orbit x = orbit y} = orbit y := by
      refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
      · simp [← (mem_filter.1 hx).2, orbit]
      · simp only [orbit, mem_insert, mem_singleton] at hx
        obtain rfl | rfl | rfl | rfl := hx <;> simp [hy_ne, hfy_ne, orbit_map, orbit_neg]
    -- A coincidence among the four points would give `-y = y` or `-f y = f y`.
    have h_card : (orbit y).card = 4 := by
      have neg_ne : -y ≠ y := mt (h_tors y) hy_ne
      have neg_map_ne : -f y ≠ f y := mt (h_tors (f y)) hfy_ne
      exact card_eq_four.2 ⟨y, f y, -y, -f y, by grind⟩
    have h_neg (x : X) : F (-x) = F x := by rw [← h_sq, h_inv, h_inv]
    have h_const : ∀ x ∈ orbit y, F x = F y := by simp [orbit, h_inv, h_neg]
    have fibre_sum : ∑ x ∈ orbit y, F x / 4 = F y := by
      simp [← sum_div, sum_congr rfl h_const, h_card]
    simpa only [fibre, fibre_sum] using isIntegral (.orderOf (F y)) (h_order y).orderOf_pos
  -- A rational algebraic integer is an integer.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = r ^ b • z :=
    portShim_int_of_isIntegral_ratCast (integral.zsmul _) ⟨_, rational.symm⟩
  have four_dvd : r ^ a + r ^ b = -4 * k := by
    apply Int.cast_injective (α := ℂ)
    push_cast [← hk] at rational ⊢
    linear_combination 4 * rational
  -- But r ≡ 1 gives r^a + r^b ≡ 2 mod 4.
  have two_mod : (r ^ a + r ^ b) % 4 = 2 := by simp [Int.add_emod, pow_mod]
  omega

end GaussSumSign

namespace New.stdLattice

/-!
## The standard lattice, the character ψ₀ and the finite Heisenberg datum

* `New.stdLattice.semichar`, `New.stdLattice.finVac`: the function `x ↦ ψ₀ (c₀ x* x / 2)`, and the
  same function set to `0` off the lattice.
-/

section FiniteHeisenberg

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.Circle _root_.GRHReadable.New.WeilData

variable (E ι : Type*) [Field E] [CMType E] [WeilData E] [Fintype ι]

/-! ### The lattice and the character -/

/-- The standard lattice Ô^ι, as an additive subgroup of the finite adelic vectors indexed by ι. -/
def _root_.GRHReadable.New.stdLattice (E ι : Type*) [Field E] [NumberField E] :
    AddSubgroup (ι → 𝔸f E) := (intVectors (Ô E) ι).toAddSubgroup

/-- The character `z ↦ ψf (j α ᾱ z)` of the finite adeles, with complex values. -/
def selfDualAddChar : AddChar (𝔸f E) ℂ :=
  coeHom.compAddChar ((ψf E).mulShift (algebraMap E (𝔸f E) j * α.1 * star α.1))

variable {E ι}

/-- The integer c₀ of the Weil data (c₀ + c̄₀ = 1), viewed as a finite adele of E. -/
def traceOneAdele : 𝔸f E := (WeilData.traceOne : E)

/-- The number ½, viewed as a finite adele of E. -/
def half {E : Type*} [Field E] [NumberField E] : 𝔸f E := (2⁻¹ : E)

lemma selfDualAddChar_apply (z : 𝔸f E) : selfDualAddChar E z = ψf E
  (algebraMap E (𝔸f E) j * α.val * star α.val * z) :=
  rfl

@[simp]
lemma norm_selfDualAddChar (z : 𝔸f E) : ‖selfDualAddChar E z‖ = 1 := norm_coe _

@[fun_prop]
lemma continuous_selfDualAddChar : Continuous (selfDualAddChar E) :=
  continuous_ψf.subtype_val.comp (continuous_const_mul _)

/-- Let E be a CM field with Weil data (ȷ = −ȷ̄, finite idele α). Let ψ₀ = `selfDualAddChar E` be
the complex character z ↦ ψ_f(ȷαᾱz) of the finite adeles. Then ψ₀(z̄) = ψ₀(−z) for every finite
adele z, because `ȷ α ᾱ` is purely imaginary. -/
lemma selfDualAddChar_star (z : 𝔸f E) : selfDualAddChar E (star z) = selfDualAddChar E (-z) := by
  rw [selfDualAddChar_apply, selfDualAddChar_apply, ← ψf_star]
  simp [mul_right_comm]

/-- The ring `Ô E` of integral finite adeles is its own dual for the pairing
`selfDualAddChar E (z * u)`. -/
lemma forall_selfDualAddChar_mul_eq_one_iff (z : 𝔸f E) :
    (∀ u ∈ Ô E, selfDualAddChar E (z * u) = 1) ↔ z ∈ Ô E := by
  -- The left side says that `d j α ᾱ z` is integral for all `d` in the different.
  simp_rw [selfDualAddChar_apply, ← mul_assoc, coe_eq_one, mul_comm (_ * z),
    forall_ψf_mul_eq_one_iff]
  -- The different is generated in `Ô E` by an idele `t`, and `t j α ᾱ` is a unit at every place.
  obtain ⟨-, -, -, t, -, h_val, h_gen⟩ :=
    exists_reduction_and_idele_generator (I := differentIdeal ℤ (𝓞 E)) differentIdeal_ne_bot
  refine (h_gen _).trans ?_
  set c : 𝔸f E := algebraMap E (𝔸f E) j * α.1 * star α.1
  have h_dual (w : FinPlace E) : Valued.v (c w) =
      WithZero.exp (multiplicity w.1 (differentIdeal ℤ (𝓞 E)) : ℤ) := WeilData.self_dual w
  -- At each place `w` the valuations of `t` and of `c = j α ᾱ` cancel.
  have h_unit (w : FinPlace E) : Valued.v (t.val w) * Valued.v (c w) = 1 := by
    rw [h_val, h_dual, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  simp [mem_Ô, ← mul_assoc, h_unit]

lemma traceOneAdele_mem : traceOneAdele ∈ Ô E := algebraMap_mem_Ô.mpr isIntegral_traceOne

@[simp]
lemma traceOneAdele_add_star : traceOneAdele + star traceOneAdele = (1 : 𝔸f E) := by
  simp [traceOneAdele, WeilData.traceOne, ← map_add, ← add_div]

omit [WeilData E] in
lemma two_mul_half : 2 * half = (1 : 𝔸f E) := by norm_num [half, two_mul, ← map_add]

omit [WeilData E] in
lemma star_half : star (half : 𝔸f E) = half := by simp [half]

attribute [grind .] traceOneAdele_add_star two_mul_half star_half

lemma selfDualAddChar_eq_one_of_mem {o : 𝔸f E} (ho : o ∈ Ô E) : selfDualAddChar E o = 1 := by
  simpa using (forall_selfDualAddChar_mul_eq_one_iff o).2 ho 1 (one_mem _)

/-- If `a = b + (t + star t) + o` with `o` integral, then `selfDualAddChar E` takes the same value
at `a` and `b`: it does not see a trace `t + star t` or an integral summand. -/
lemma selfDualAddChar_congr {a b o : 𝔸f E} (t : 𝔸f E) (ho : o ∈ Ô E)
    (h_eq : a = b + (t + star t) + o) :
    selfDualAddChar E a = selfDualAddChar E b := by
  have h_trace : selfDualAddChar E t * selfDualAddChar E (star t) = 1 := by
    simp [selfDualAddChar_star, ← map_add_eq_mul]
  simp [h_eq, map_add_eq_mul, h_trace, selfDualAddChar_eq_one_of_mem ho]

/-! ### The vacuum and the Heisenberg datum -/

/-- For a finite adelic vector x, the complex number ψ₀(c₀ x* x / 2). It equals ψ_f(−y* y / 4) at
y = αx (`New.stdLattice.semichar_eq_ψf`) and is a sign on the lattice Ô^ι. -/
def semichar (x : ι → 𝔸f E) : ℂ := selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x)

open scoped _root_.Classical in
/-- The finite vacuum: `semichar x = ψ₀ (c₀ x* x / 2)` on the lattice `Ô ^ ι` and `0` off it. -/
def finVac (x : ι → 𝔸f E) : ℂ :=
  if x ∈ stdLattice E ι then selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x) else 0

lemma finVac_of_mem {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) : finVac x = semichar x :=
  ite_eq_left hx

lemma finVac_of_notMem {x : ι → 𝔸f E} (hx : x ∉ stdLattice E ι) : finVac x = 0 := ite_eq_right hx

variable (E ι)

/-- The Heisenberg datum on finite adelic vectors with bicharacter `β x y = ψ₀ (y* x / 2)`. -/
def finHeisenberg : Heisenberg (ι → 𝔸f E) where
  β x y := selfDualAddChar E (half * star y ⬝ᵥ x)
  add_left := by simp [mul_add, map_add_eq_mul]
  add_right := by simp [mul_add, map_add_eq_mul]
  self_eq_one x := by
    -- As `traceOneAdele + star traceOneAdele = 1`, the self-conjugate `half * star x ⬝ᵥ x` is a
    -- trace `t + star t`.
    rw [selfDualAddChar_congr (b := 0) (traceOneAdele * half * star x ⬝ᵥ x) (zero_mem _),
      map_zero_eq_one]
    simp [half, ← star_dotProduct, ← add_mul]
  norm_eq_one x y := norm_selfDualAddChar (half * star y ⬝ᵥ x)
  cont := by fun_prop

end FiniteHeisenberg

/-!
## The twisted lattice indicator as a vacuum

* `New.stdLattice.mem_stdLattice_iff_selfDualAddChar`, `New.integral_selfDualAddChar_stdLattice`:
  the lattice is self-dual for `selfDualAddChar (y* x)`, so `y ↦ selfDualAddChar (x* y)` integrates
  over it to `1` or `0` as `x` lies in it or not.
-/

section FiniteVacuum

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.New.Heisenberg

section

variable {E ι : Type*} [Field E] [NumberField E]

/-! ### The lattice and its measure -/

open scoped _root_.Classical in
lemma isOpen_stdLattice [Fintype ι] : (stdLattice E ι).IsOpen := isOpen_intVectors isOpen_Ô

end

variable {E ι : Type*} [Field E] [CMType E]

lemma mem_stdLattice {x : ι → 𝔸f E} : x ∈ stdLattice E ι ↔ ∀ i : ι, x i ∈ Ô E := .rfl

lemma isCompact_stdLattice : IsCompact (stdLattice E ι).carrier :=
  isCompact_pi_infinite fun _ ↦ isCompact_Ô

variable [Fintype ι]

variable (E) in
/-- The Haar measure on n-tuples of finite adeles of E that gives the lattice Ô^n mass one. -/
noncomputable def _root_.GRHReadable.New.latticeMeasure (n : Type*) [Fintype n] : Measure (n → 𝔸f E) :=
  addHaarMeasure ⟨⟨stdLattice E n, isCompact_stdLattice⟩, by simp [isOpen_stdLattice.interior_eq]⟩
  deriving IsAddHaarMeasure

/-- For a CM field E, the Haar measure `latticeMeasure` on ι-tuples of finite adeles of E, which is
normalised so that Ô^ι has mass one, gives the standard lattice Ô^ι (`stdLattice E ι`) measure 1. -/
@[simp]
lemma _root_.GRHReadable.New.latticeMeasure_stdLattice : latticeMeasure E ι (stdLattice E ι) = 1 :=
  addHaarMeasure_self

/-- An element `g` of the finite unitary group `New.Gf` preserves the form `x* y`. -/
@[simp]
lemma star_mulVec_dotProduct_mulVec [DecidableEq ι] (g : Gf E ι) (x y : ι → 𝔸f E) :
    star (g.val.val *ᵥ x) ⬝ᵥ g.val.val *ᵥ y = star x ⬝ᵥ y := by
  simpa using U.form_mulVec_mulVec g x y

/-- For `y` and `z` in the lattice `Ô ^ ι`, the product `z* y` is integral. -/
lemma star_dotProduct_mem {y z : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) (hz : z ∈ stdLattice E ι) :
    star z ⬝ᵥ y ∈ Ô E := sum_mem fun i _ ↦ mul_mem (star_mem_Ô (hz i)) (hy i)

/-! ### The vacuum and self-duality -/

variable [WeilData E]

/-- Let ψ₀(z) = ψ_f(ȷαᾱz) be the self-dual character of the finite adeles
(`New.stdLattice.selfDualAddChar`), and let `c₀` be the integer of the Weil data with c₀ + c̄₀ = 1
(`traceOneAdele`). For finite adelic vectors `x` and `y`, `semichar x * semichar y * β x y = ψ₀ (c̄₀
y* x) * semichar (x + y)`, where `semichar x = ψ₀ (c₀ x* x / 2)` and `β x y = ψ₀ (y* x / 2)` is the
bicharacter of `New.stdLattice.finHeisenberg`. -/
lemma semichar_add (x y : ι → 𝔸f E) :
    semichar x * semichar y * (finHeisenberg E ι).β x y =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) * semichar (x + y) := by
  -- Both sides are values of `selfDualAddChar E`; the arguments differ by a trace `t + star t`,
  -- which `selfDualAddChar E` kills.
  simp only [semichar, finHeisenberg, ← map_add_eq_mul, star_add, dotProduct_add, add_dotProduct]
  apply selfDualAddChar_congr (-traceOneAdele * half * star x ⬝ᵥ y) (zero_mem _)
  -- The terms in `star x ⬝ᵥ y` cancel; for `star y ⬝ᵥ x` use `2 * half = 1` and
  -- `traceOneAdele + star traceOneAdele = 1`.
  grind [star_half, star_dotProduct, star_neg, star_mul']

/-- For `y` in the lattice `New.stdLattice E ι` and any `x`,
`finVac x * finVac y * β x y = finVac (x + y)`, where `β` is the bicharacter of
`New.stdLattice.finHeisenberg`. -/
lemma finVac_add {y : ι → 𝔸f E} (x : ι → 𝔸f E) (hy : y ∈ stdLattice E ι) :
    finVac x * finVac y * (finHeisenberg E ι).β x y = finVac (x + y) := by
  by_cases hx : x ∈ stdLattice E ι
  · -- On the lattice the factor in `semichar_add` is `selfDualAddChar E` of an integral element,
    -- hence `1`.
    have h_one : selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
        (star_dotProduct_mem hx hy))
    simp [finVac_of_mem, hx, hy, add_mem hx hy, semichar_add, h_one]
  · have h_add : x + y ∉ stdLattice E ι := mt (add_mem_cancel_right hy).1 hx
    rw [finVac_of_notMem hx, finVac_of_notMem h_add, zero_mul, zero_mul]

lemma semichar_mul_self {y : ι → 𝔸f E} (hy : y ∈ stdLattice E ι) :
    semichar y * semichar y = 1 := by
  -- This is `finVac_add` for `-y` and `y`, as `β y y = 1`.
  simpa [hy, semichar, finVac, self_eq_one] using finVac_add (-y) hy

/-- The lattice `Ô ^ ι` is its own dual for the pairing `ψ₀ (y* x)`: `x` lies in it if and only if
the pairing of `x` with every lattice vector `y` is trivial. -/
lemma mem_stdLattice_iff_selfDualAddChar {x : ι → 𝔸f E} :
    x ∈ stdLattice E ι ↔ ∀ y ∈ stdLattice E ι, selfDualAddChar E (star y ⬝ᵥ x) = 1 := by
  classical
  refine ⟨fun hx y hy ↦ selfDualAddChar_eq_one_of_mem (star_dotProduct_mem hx hy), fun h i ↦ ?_⟩
  -- Test against `y = star (Pi.single i u)` and use that `Ô E` is its own dual for
  -- `selfDualAddChar E`.
  refine (forall_selfDualAddChar_mul_eq_one_iff _).1 fun u hu ↦ ?_
  have h_mem : star (Pi.single i u) ∈ stdLattice E ι := by
    simp [mem_stdLattice, Pi.single_apply, ite_mem, hu, star_mem_Ô]
  simpa [mul_comm] using h _ h_mem

open scoped _root_.Classical in
/-- The integral of `y ↦ selfDualAddChar (x* y)` over the lattice `New.stdLattice E ι`, for
`New.latticeMeasure`, is `1` if `x` lies in the lattice and `0` otherwise. -/
lemma _root_.GRHReadable.New.integral_selfDualAddChar_stdLattice (x : ι → 𝔸f E) :
    ∫ y : ι → 𝔸f E in stdLattice E ι, selfDualAddChar E (star x ⬝ᵥ y) ∂latticeMeasure E ι =
      if x ∈ stdLattice E ι then 1 else 0 := by
  -- The integrand is a character, trivial on the lattice exactly when `x` lies in it; apply
  -- orthogonality of characters (`setIntegral_char`).
  have h_triv : (∀ y ∈ stdLattice E ι, selfDualAddChar E (star x ⬝ᵥ y) = 1) ↔ x ∈ stdLattice E
    ι := by
    simp [star_dotProduct x, selfDualAddChar_star, map_neg_eq_inv,
      ← mem_stdLattice_iff_selfDualAddChar]
  rw [setIntegral_char isOpen_stdLattice fun y y' ↦ by rw [dotProduct_add, map_add_eq_mul]]
  simp [h_triv, real_def]

open scoped _root_.Classical in
/-- The function `New.stdLattice.finVac` is a vacuum for the Heisenberg datum
`New.stdLattice.finHeisenberg` with respect to the measure `New.latticeMeasure`. -/
instance isVacuum_finVac : (finHeisenberg E ι).IsVacuum (latticeMeasure E ι) finVac := by
  have even (x : ι → 𝔸f E) : finVac (-x) = finVac x := by simp [finVac]
  have cont : Continuous (finVac : (ι → 𝔸f E) → ℂ) :=
    IsClopen.continuous_indicator ⟨isCompact_stdLattice.isClosed, isOpen_stdLattice⟩ (by fun_prop)
  have vac_sq (x : ι → 𝔸f E) (hx : x ∈ stdLattice E ι) : finVac x * finVac x = 1 := by
    rw [finVac_of_mem hx, semichar_mul_self hx]
  -- `finVac` is real because its values are `0` and `±1`.
  have real (x : ι → 𝔸f E) : starRingEnd ℂ (finVac x) = finVac x := by
    by_cases hx : x ∈ stdLattice E ι
    · obtain h | h := mul_self_eq_one_iff.1 (vac_sq x hx) <;> simp [h]
    · simp [finVac_of_notMem hx]
  refine ⟨cont, by simp [finVac], even, real, fun y x ↦ ?_,
    cont.integrable_of_hasCompactSupport (.intro isCompact_stdLattice fun x ↦ finVac_of_notMem)⟩
  -- On the lattice the integrand is a constant times the character
  -- `z ↦ selfDualAddChar E (star x ⬝ᵥ z)`: expand `finVac (x - y - z)` by `finVac_add`; the factors
  -- `β z y` and `β y z` cancel.
  set H : Heisenberg (ι → 𝔸f E) := finHeisenberg E ι
  have integrand (z : ι → 𝔸f E) (hz : z ∈ stdLattice E ι) :
      finVac z * (H.β z y * (H.β (z + y) x * finVac (x - (z + y)))) =
        finVac (x - y) / H.β x y * selfDualAddChar E (star x ⬝ᵥ z) := by
    have h_shift : finVac (x - (z + y)) = finVac (x - y) * finVac z * H.β (x - y) (-z) := by
      rw [← even z, finVac_add (x - y) (neg_mem hz), ← sub_eq_add_neg, sub_sub, add_comm y z]
    have β_sq : H.β z x ^ 2 = selfDualAddChar E (star x ⬝ᵥ z) := by
      simp [H, finHeisenberg, sq, ← map_add_eq_mul, ← two_mul, ← mul_assoc, two_mul_half]
    rw [h_shift, ← β_sq, H.add_left z y x, sub_eq_add_neg x y, add_left, beta_neg_right x z,
      beta_neg_right (-y) z, beta_neg_right z y, div_eq_mul_inv,
        inv_eq_of_mul_eq_one_right (beta_mul_beta x y)]
    calc _ = finVac z * finVac z * (H.β z y * H.β y z) *
          (finVac (x + -y) * H.β y x * H.β z x ^ 2) := by ring
      _ = finVac (x + -y) * H.β y x * H.β z x ^ 2 := by simp [vac_sq z hz, beta_mul_beta]
  -- Off the lattice it vanishes, and the character integrates to `1` or `0` as `x` is in it or not.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [finVac_of_notMem hz],
    setIntegral_congr_fun isOpen_stdLattice.measurableSet integrand, integral_const_mul,
    integral_selfDualAddChar_stdLattice x]
  -- For `x` in the lattice this is `finVac_add` for `-y` and `x`; otherwise both sides are `0`.
  split_ifs with hx
  · rw [mul_one, ← neg_add_eq_sub, ← finVac_add (-y) hx, even, beta_neg_left,
      mul_div_cancel_right₀ _ (beta_ne_zero x y)]
  · simp [finVac_of_notMem hx]

end FiniteVacuum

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

section

variable {E ι κ B B' : Type*} [Ring B] [Ring B'] {S : Subring B} {g u : Bˣ}

/-! ### Saturating matrices -/

/-- Units `g`, `u` of a ring satisfy this relation over a subring `S` when `u` and `g u` lie in `S`
and `u⁻¹ = l + m g` for some `l`, `m` in `S`. For matrices and the lattice `Λ` of vectors with
entries in the subring this implies `u Λ = Λ ∩ g⁻¹ Λ`. -/
def IsSaturating (S : Subring B) (g u : Bˣ) : Prop :=
  ↑u ∈ S ∧ g.val * u ∈ S ∧ ∃ l ∈ S, ∃ m ∈ S, ↑u⁻¹ = l + m * g

lemma IsSaturating.inv_mul_mem (h : IsSaturating S g u) {x : B} (hx : x ∈ S)
    (hgx : g.val * x ∈ S) : u⁻¹.val * x ∈ S := by
  obtain ⟨-, -, l, hl, m, hm, hlm⟩ := h
  simpa [hlm, add_mul, mul_assoc] using add_mem (mul_mem hl hx) (mul_mem hm hgx)

/-- A ring homomorphism `f` that maps the subring `S` into `S'` carries a unit `u` that saturates
`g` over `S` (`New.IsSaturating`) to a unit that saturates `f g` over `S'`. -/
lemma IsSaturating.map_of_le_comap (h : IsSaturating S g u) (f : B →+* B') {S' : Subring B'}
    (h_le : S ≤ Subring.comap f S') : IsSaturating S' (g.map f) (u.map f) := by
  obtain ⟨hu, hgu, l, hl, m, hm, hlm⟩ := h
  exact ⟨h_le hu, by simpa using h_le hgu, f l, h_le hl, f m, h_le hm, by simp [hlm]⟩

/-- If `u` saturates `g`, and `k`, `k'` and their inverses lie in `S`, then `k'⁻¹ u` saturates
`k g k'`. -/
lemma IsSaturating.mul_of_mem (h : IsSaturating S g u) {k k' : Bˣ} (hk : k.val ∈ S)
    (hk_inv : k⁻¹.val ∈ S) (hk' : k'.val ∈ S) (hk'_inv : k'⁻¹.val ∈ S) :
    IsSaturating S (k * g * k') (k'⁻¹ * u) := by
  obtain ⟨hu, hgu, l, hl, m, hm, hlm⟩ := h
  exact ⟨mul_mem hk'_inv hu, by simpa [mul_assoc] using mul_mem hk hgu, l * k', mul_mem hl hk',
    m * k⁻¹, mul_mem hm hk_inv, by simp [hlm, add_mul, mul_assoc]⟩

lemma IsSaturating.of_mem (hg : ↑g ∈ S) : IsSaturating S g 1 :=
  ⟨one_mem S, by simpa using hg, 1, one_mem S, 0, zero_mem S, by simp⟩

lemma IsSaturating.val_mem (h : IsSaturating S g u) : u.val ∈ S := h.1

lemma IsSaturating.mul_val_mem (h : IsSaturating S g u) : g.val * u.val ∈ S := h.2.1

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.Valued _root_.GRHReadable.New.IsSaturating

variable [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] [Fintype κ]
  (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E}

@[local simp]
lemma mem_subring_matrix_iff {x : Matrix ι ι B} : x ∈ S.matrix ↔ ∀ i j : ι, x i j ∈ S := .rfl

/-- The norm of the idele that is `x` at the place `w` and `1` elsewhere
(`New.locFullIdele`) is the absolute value of `x` in the completion at `w`. -/
lemma ideleAbs_locFullIdele (w : FinPlace E) (x : (LocField w)ˣ) :
    ideleAbs (locFullIdele w x) = ‖x.val‖ := finIdeleAbs_locIdele x

/-- If `u` saturates `b` over integral matrices (`New.IsSaturating`), then at every finite place
`w` the component of `u` saturates the component of `b` over `O_w`. -/
lemma IsSaturating.map_evalAt (h : IsSaturating (Ô E).matrix b u) (w : FinPlace E) :
    IsSaturating (LocInt w).matrix (b.map (evalAt w)) (u.map (evalAt w)) :=
  h.map_of_le_comap (evalAt w).mapMatrix fun _ hx i j ↦ mem_Ô.1 (hx i j) w

/-- Two matrices that saturate the same matrix `x` over the integers `O_w` of the completion at
`w` (`New.IsSaturating`) have determinants of the same valuation. -/
lemma IsSaturating.v_det_eq {x y z : GL ι (LocField w)}
    (hy : IsSaturating (LocInt w).matrix x y) (hz : IsSaturating (LocInt w).matrix x z) :
    v y.val.det = v z.val.det := by
  -- They differ by an element of GL(O_w), whose determinant has valuation 1.
  have h_mem : y⁻¹ * z ∈ intGL ι (LocInt w).toSubring := by
    rw [mem_intGL, _root_.mul_inv_rev, inv_inv]
    exact ⟨hy.inv_mul_mem hz.val_mem hz.mul_val_mem, hz.inv_mul_mem hy.val_mem hy.mul_val_mem⟩
  exact eq_of_inv_mul_eq_one (by simpa using (mem_intGL_iff_det.1 h_mem).2)

/-- If `u` saturates `b` over integral matrices and `k`, `k'` lie in `GL_ι(Ô)`, then `k'⁻¹ * u`
saturates `k * b * k'`. -/
lemma IsSaturating.mul_of_mem_intGL (h : IsSaturating (Ô E).matrix b u) (hk : k ∈ intGL ι (Ô E))
    (hk' : k' ∈ intGL ι (Ô E)) : IsSaturating (Ô E).matrix (k * b * k') (k'⁻¹ * u) :=
  h.mul_of_mem (mem_intGL.1 hk).1 (mem_intGL.1 hk).2 (mem_intGL.1 hk').1 (mem_intGL.1 hk').2

/-! ### Elementary divisors -/

/-- Elementary divisors over `Ô`: every `g` in `GL_ι(𝔸_f)` is `k * diag(d) * k'` with `k`, `k'` in
`GL_ι(Ô)` and ideles `d i`. -/
lemma exists_eq_mul_diagGL_mul :
    ∃ k ∈ intGL ι (Ô E), ∃ k' ∈ intGL ι (Ô E), ∃ d : ι → (𝔸f E)ˣ, g = k * diagGL d * k' := by
  obtain ⟨k, hk, k', hk', d, hg⟩ := isValuationPair_Ô.smith_normal_form g.val
  lift d to ι → (𝔸f E)ˣ using by simpa [hg] using g.det.isUnit
  exact ⟨k, hk, k', hk', d, Units.ext hg⟩

/-- The denominator of a finite idele `x`: the idele with component `1` where `x` is integral and
`x⁻¹` elsewhere. If `x` has order `μ` at `w`, its denominator has order `max 0 (-μ)` there. -/
def denominatorIdele (x : (𝔸f E)ˣ) : (𝔸f E)ˣ where
  val := idem {w : FinPlace E | v (x.val w) ≤ 1} +
    idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x⁻¹.val
  inv := idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val
  val_inv := by grind [idem_compl, idem_mul_self, Units.inv_mul]
  inv_val := by grind [idem_compl, idem_mul_self, Units.inv_mul]

/-- The inverse of the denominator of `x` is `1` where `x` is integral and `x` elsewhere. -/
lemma coe_inv_denominatorIdele (x : (𝔸f E)ˣ) :
    (denominatorIdele x)⁻¹.val =
      idem {w : FinPlace E | v (x.val w) ≤ 1} + idem {w : FinPlace E | v (x.val w) ≤ 1}ᶜ * x.val :=
      rfl

/-- The valuation of the denominator of `x` at `w` is the inverse of `max 1 |x_w|`. -/
lemma v_denominatorIdele (x : (𝔸f E)ˣ) (w : FinPlace E) :
    v ((denominatorIdele x).val w) = (max 1 (v (x.val w)))⁻¹ := by
  have h_inv : x⁻¹.val w = (x.val w)⁻¹ := map_units_inv (evalAt w) x
  by_cases h_int : v (x.val w) ≤ 1 <;> simp [denominatorIdele, h_int, h_inv, le_of_not_ge]

/-- For finite ideles `d i`, the diagonal matrix of their denominators (`New.denominatorIdele`)
saturates the diagonal matrix of the `d i` over integral matrices (`New.IsSaturating`). -/
lemma isSaturating_diagGL (d : ι → (𝔸f E)ˣ) :
    IsSaturating (Ô E).matrix (diagGL d) (diagGL fun i : ι ↦ denominatorIdele (d i)) := by
  have h_diag {a : ι → 𝔸f E} (ha : ∀ i : ι, a i ∈ Ô E) : diagonal a ∈ (Ô E).matrix :=
    fun i j ↦ by simp [diagonal_apply, ite_mem, ha]
  -- The inverse of the denominator of `d i` is `1` on the set `S i` and `d i` off it.
  let S (i : ι) : Set (FinPlace E) := {w : FinPlace E | v ((d i).val w) ≤ 1}
  have h_integral (i : ι) : (denominatorIdele (d i)).val ∈ Ô E :=
    mem_Ô.2 fun w ↦ (v_denominatorIdele (d i) w).trans_le (inv_le_one_of_one_le₀ (le_max_left _ _))
  refine ⟨h_diag h_integral, ?_, _, h_diag fun i ↦ idem_mem_Ô (S i),
    _, h_diag fun i ↦ idem_mem_Ô (S i)ᶜ, ?_⟩
  · rw [coe_diagGL, coe_diagGL, diagonal_mul_diagonal]
    refine h_diag fun i ↦ mem_Ô.2 fun w ↦ ?_
    have h_le : v ((d i).val w) * (max 1 (v ((d i).val w)))⁻¹ ≤ 1 :=
      mul_inv_le_one_of_le₀ (le_max_right _ _) zero_le
    simpa [v_denominatorIdele] using h_le
  · rw [← map_inv, coe_diagGL, coe_diagGL, diagonal_mul_diagonal, diagonal_add]
    exact congrArg diagonal (funext fun i ↦ coe_inv_denominatorIdele (d i))

/-! ### The chosen saturating matrix -/

/-- Let `g` be an invertible `ι × ι` matrix over the finite adeles of the number field `E`. Some
invertible `u` saturates `g` over the matrices with entries in `Ô E` (`New.IsSaturating`): `u` and
`g * u` are integral and `u⁻¹ = l + m * g` for integral `l`, `m`. Thus `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`. -/
lemma IsSaturating.exists_isSaturating :
    ∃ u : (Matrix ι ι (𝔸f E))ˣ, IsSaturating (Ô E).matrix g u := by
  -- For `g = k * diag(d) * k'` take `k'⁻¹` times the diagonal matrix of the denominators.
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul g
  exact ⟨_, (isSaturating_diagGL d).mul_of_mem_intGL hk hk'⟩

/-- For g in GL_ι(𝔸_f), a chosen u in GL_ι(𝔸_f) that saturates g over integral matrices
(`New.IsSaturating`): u and gu are integral, and u⁻¹ = l + mg for some integral matrices l, m. -/
def saturatingElem : Subtype (IsSaturating (Ô E).matrix g) :=
  (nonempty_subtype.mpr (IsSaturating.exists_isSaturating g)).some

/-- Let u be the matrix `New.saturatingElem` chosen for b, with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι. If y saturates
the component of b at w over O_w (`New.IsSaturating`), then det u at w and det y have the same
valuation. -/
lemma IsSaturating.v_det_saturatingElem {b : GL ι (𝔸f E)} {w : FinPlace E} {y : GL ι (LocField w)}
    (h : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    v ((saturatingElem b).val.val.det w) = v y.val.det := by
  simpa [← evalAt_apply, RingHom.map_det] using
    ((saturatingElem b).property.map_evalAt w).v_det_eq h

/-- If the component of `b` at `w` is `1`, then the determinant of the matrix `New.saturatingElem`
chosen for `b` has valuation `1` at `w`. -/
lemma v_det_saturatingElem_eq_one (hb : b.map (evalAt w) = 1) :
    v ((saturatingElem b).val.val.det w) = 1 := by
  have h_sat : IsSaturating (LocInt w).matrix (b.map (evalAt w)) 1 := .of_mem (by simp [hb])
  simpa using h_sat.v_det_saturatingElem

end

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.Valued _root_.GRHReadable.New.IsSaturating

attribute [local simp] mem_subring_matrix_iff

variable {E ι κ B : Type*} [Ring B] {S : Subring B} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] (g : GL ι (𝔸f E)) {u b b' k k' : GL ι (𝔸f E)} {w : FinPlace E} [WeilData E]

/-! ### The multiplier on `GL_ι(𝔸_f)` -/

/-- The homomorphism x ↦ υ(x)|x|^(−1/2) from the ideles of E to ℂ, with υ the splitting
character and |x| the idele norm. -/
@[local simp]
def chiAdelic : (𝔸 E)ˣ →* ℂ where
  toFun x := υ.1 x * (↑√(ideleAbs x))⁻¹
  map_one' := by simp
  map_mul' := by simp [field]

/-- The character x ↦ υ(x)|x|^(−1/2) of the finite ideles of E, x being extended by 1 at
infinity. -/
def chiFin : (𝔸f E)ˣ →* ℂ := chiAdelic (E := E).comp finIdeleIncl

/-- The character `χ_f = υ |·|^(-1/2)` of the finite ideles (`New.chiFin`) takes the same value on
two finite ideles that have the same valuation at every finite place. -/
lemma chiFin_congr {x y : (𝔸f E)ˣ} (h_val : ∀ w : FinPlace E, v (x.val w) = v (y.val w)) :
    chiFin x = chiFin y := by
  simp [chiFin, upsilon_eq_prod_mul_of_v_eq y, ideleAbs, FinitePlace.norm_def, h_val]

/-- For g in GL_ι(𝔸_f), Δ_f(g) = χ_f(det u), where u is the matrix `New.saturatingElem` chosen for
g, with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι. -/
def glMultiplier : ℂ := chiFin (GeneralLinearGroup.det (saturatingElem g).val)

lemma IsSaturating.glMultiplier_eq (h : IsSaturating (Ô E).matrix b u) :
    glMultiplier b = chiFin u.det := by
  refine chiFin_congr fun w ↦ ?_
  simpa [← evalAt_apply, RingHom.map_det] using (h.map_evalAt w).v_det_saturatingElem

lemma chiFin_det_eq_one_of_mem (hk : k ∈ intGL ι (Ô E)) : chiFin k.det = 1 := by
  refine (chiFin_congr fun w ↦ ?_).trans chiFin.map_one
  simpa [← evalAt_apply, RingHom.map_det] using (mem_intGL_iff_det.1 (mem_intGL_Ô.1 hk w)).2

/-- Let `g`, `k`, `k'` be in `GL_ι(𝔸_f)` for the finite adeles of `E`, with `k` and `k'` in the
integral subgroup `GL_ι(Ô)`. Then the multiplier `Δ_f` (`New.glMultiplier`) takes the same value
at `k * g * k'` and at `g`. -/
lemma glMultiplier_mul_of_mem (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E)) :
    glMultiplier (k * g * k') = glMultiplier g := by
  obtain ⟨u, h⟩ := IsSaturating.exists_isSaturating g
  rw [(h.mul_of_mem_intGL hk hk').glMultiplier_eq, h.glMultiplier_eq, map_mul, map_mul,
    chiFin_det_eq_one_of_mem (inv_mem hk'), one_mul]

/-! ### The formula in the elementary divisors, and the laws -/

/-- The multiplier in terms of elementary divisors: if `k`, `k'` lie in `GL_ι(Ô)`, the multiplier of
`k * diag(d) * k'` is the product of `χ_f` at the denominators of the `d i`. As `χ_f` depends only
on orders (`New.chiFin_congr`), this is `∏_w χ_f(ϖ_w) ^ (∑_i max 0 (-μ_{w,i}))`, where `μ_{w,i}` is
the order of `d i` at `w`. -/
theorem glMultiplier_mul_diagGL_mul (hk : k ∈ intGL ι (Ô E)) (hk' : k' ∈ intGL ι (Ô E))
    (d : ι → (𝔸f E)ˣ) :
    glMultiplier (k * diagGL d * k') = ∏ i : ι, chiFin (denominatorIdele (d i)) := by
  have h_det : (diagGL fun i : ι ↦ denominatorIdele (d i)).det = ∏ i : ι, denominatorIdele (d i) :=
    Units.ext (by simp)
  rw [glMultiplier_mul_of_mem _ hk hk', (isSaturating_diagGL d).glMultiplier_eq, h_det, map_prod]

/-- Let `den x` be the denominator of a finite idele `x` (`New.denominatorIdele`). Then
`χ_f (den x⁻¹) = χ_f x * χ_f (den x)` for `χ_f = υ |·|^(-1/2)`: this is the identity
`max 0 μ = μ + max 0 (-μ)` for the orders `μ` of `x`. -/
lemma chiFin_denominatorIdele_inv (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele x⁻¹) = chiFin x * chiFin (denominatorIdele x) := by
  refine (chiFin_congr fun w ↦ ?_).trans (chiFin.map_mul x (denominatorIdele x))
  have h_inv : x⁻¹.val w = (x.val w)⁻¹ := map_units_inv (evalAt w) x
  have h_ne : v (x.val w) ≠ 0 := by simpa using (x.isUnit.map (evalAt w)).ne_zero
  have h_max : max 1 (v (x.val w))⁻¹ = (v (x.val w))⁻¹ * max 1 (v (x.val w)) := by
    rw [mul_max, mul_one, inv_mul_cancel₀ h_ne, max_comm]
  simp [v_denominatorIdele, h_inv, h_max, mul_comm]

/-- The character `χ_f = υ |·|^(-1/2)` of the finite ideles turns the conjugation of `E` into
complex conjugation, as `υ (star x)` is the inverse of `υ x` on the unit circle. -/
lemma chiFin_star (x : (𝔸f E)ˣ) : chiFin (star x) = conj (chiFin x) := by
  have h_incl : finIdeleIncl (star x) = star (finIdeleIncl x) :=
    Units.ext (Prod.ext (star_one _).symm rfl)
  simp [chiFin, h_incl, chiAdelic, ← Circle.coe_inv_eq_conj, ← υ_star]

/-- For a finite idele `x`, the value of `χ_f = υ |·|^(-1/2)` at the denominator
(`New.denominatorIdele`) of `star x` is the complex conjugate of its value at the denominator of
`x`. -/
lemma chiFin_denominatorIdele_star (x : (𝔸f E)ˣ) :
    chiFin (denominatorIdele (star x)) = conj (chiFin (denominatorIdele x)) := by
  rw [← chiFin_star]
  exact chiFin_congr fun w ↦ by simp only [v_denominatorIdele, Units.coe_star, v_star_apply]

/-- For an invertible matrix `g` over the finite adeles of `E`, Δ_f(g⁻¹) = υ(det g)|det g|^(−1/2)
Δ_f(g), where `chiFin` is the character x ↦ υ(x)|x|^(−1/2) with υ the splitting character of the
Weil data. Here Δ_f(g) = χ_f(det u) (`New.glMultiplier`), where `u` is the chosen matrix with
uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι. -/
lemma glMultiplier_inv : glMultiplier g⁻¹ = chiFin g.det * glMultiplier g := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul g
  have h_inv : (k * diagGL d * k')⁻¹ = k'⁻¹ * diagGL d⁻¹ * k⁻¹ := by simp [map_inv, mul_assoc]
  have h_det : chiFin (k * diagGL d * k').det = ∏ i : ι, chiFin (d i) := by
    have h_diag : (diagGL d).det = ∏ i : ι, d i := Units.ext (by simp)
    simp [chiFin_det_eq_one_of_mem hk, chiFin_det_eq_one_of_mem hk', h_diag]
  rw [h_inv, glMultiplier_mul_diagGL_mul (inv_mem hk') (inv_mem hk), h_det,
    glMultiplier_mul_diagGL_mul hk hk', ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ chiFin_denominatorIdele_inv (d i)

/-- An invertible matrix `g` over the finite adeles and its transpose have the same elementary
divisors, hence the same multiplier `Δ_f` (`New.glMultiplier`). -/
lemma glMultiplier_transposeGL : glMultiplier (transposeGL g) = glMultiplier g := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul g
  have h_transpose : transposeGL (k * diagGL d * k') = transposeGL k' * diagGL d * transposeGL k :=
    Units.ext (by simp [mul_assoc])
  rw [h_transpose, glMultiplier_mul_diagGL_mul hk hk', glMultiplier_mul_diagGL_mul
    ((transposeGL_mem_intGL_iff k').2 hk') ((transposeGL_mem_intGL_iff k).2 hk)]

/-- For `γ` in `GL_ι` over the finite adeles of the CM field `E`, applying the conjugation of `E`
entrywise to `γ` replaces its multiplier Δ_f(γ) (`New.glMultiplier`) by the complex conjugate. Here
Δ_f(γ) = χ_f(det u), where χ_f(x) = υ(x)|x|^(−1/2) (`New.chiFin`) and `u` is the chosen matrix with
uÔ^ι = Ô^ι ∩ γ⁻¹Ô^ι. -/
lemma glMultiplier_map_star (γ : GL ι (𝔸f E)) :
    glMultiplier (γ.map (starRingEnd (𝔸f E))) = conj (glMultiplier γ) := by
  obtain ⟨k, hk, k', hk', d, rfl⟩ := exists_eq_mul_diagGL_mul γ
  have h_mem {x : GL ι (𝔸f E)} (hx : x ∈ intGL ι (Ô E)) :
      x.map (starRingEnd (𝔸f E)) ∈ intGL ι (Ô E) :=
    mem_intGL.2 ⟨fun i j ↦ star_mem_Ô ((mem_intGL.1 hx).1 i j),
      fun i j ↦ star_mem_Ô ((mem_intGL.1 hx).2 i j)⟩
  have h_diag : (diagGL d).map (starRingEnd (𝔸f E)) = diagGL fun i : ι ↦ star (d i) :=
    Units.ext (diagonal_map (star_zero _))
  rw [map_mul, map_mul, h_diag, glMultiplier_mul_diagGL_mul (h_mem hk) (h_mem hk')]
  simp [glMultiplier_mul_diagGL_mul hk hk', chiFin_denominatorIdele_star]

/-- Let E be a CM field with Weil data and `b` an element of `GL_ι(𝔸_f)`. The multiplier `Δ_f`
(`New.glMultiplier`) of the conjugate transpose `star b` is the complex conjugate of `Δ_f b`. Here
Δ_f(b) = χ_f(det u), where u is the chosen matrix with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι, χ_f = υ|·|^(−1/2), and
υ is the splitting character of the Weil data. -/
lemma glMultiplier_star : glMultiplier (star b) = conj (glMultiplier b) := by
  have h_star : star b = transposeGL (b.map (starRingEnd (𝔸f E))) := Units.ext rfl
  rw [h_star, glMultiplier_transposeGL, glMultiplier_map_star]

/-- Let `b`, `b'` be invertible `ι × ι` matrices over the finite adeles of `E` such that at every
finite place at least one of them has component `1`. Then the multiplier `Δ_f` (`New.glMultiplier`)
satisfies `Δ_f (b * b') = Δ_f b * Δ_f b'`. Here `Δ_f g = χ_f (det u)`, where `u` is a chosen matrix
with `u Ô^ι = Ô^ι ∩ g⁻¹ Ô^ι`. -/
lemma glMultiplier_mul_of_map_evalAt_eq_one
    (h_supp : ∀ x : FinPlace E, b.map (evalAt x) = 1 ∨ b'.map (evalAt x) = 1) :
    glMultiplier (b * b') = glMultiplier b * glMultiplier b' := by
  -- The valuation at `w` of the determinant of the chosen matrix depends only on the component at
  -- `w`, and it is `1` for the component `1`.
  rw [glMultiplier, glMultiplier, glMultiplier, ← map_mul]
  refine chiFin_congr fun w ↦ ?_
  have h_local {x y : GL ι (𝔸f E)} (hxy : x.map (evalAt w) = y.map (evalAt w)) :
      v ((saturatingElem x).val.val.det w) = v ((saturatingElem y).val.val.det w) := by
    obtain ⟨u, hu⟩ : ∃ u : GL ι (𝔸f E), IsSaturating (Ô E).matrix y u := exists_isSaturating y
    have h_sat : IsSaturating (LocInt w).matrix (x.map (evalAt w)) (u.map (evalAt w)) := by
      simpa only [hxy] using hu.map_evalAt w
    rw [h_sat.v_det_saturatingElem, (hu.map_evalAt w).v_det_saturatingElem]
  obtain hb | hb' := h_supp w
  · have h_comp : (b * b').map (evalAt w) = b'.map (evalAt w) := by rw [map_mul, hb, one_mul]
    simp [h_local h_comp, v_det_saturatingElem_eq_one hb]
  · have h_comp : (b * b').map (evalAt w) = b.map (evalAt w) := by rw [map_mul, hb', mul_one]
    simp [h_local h_comp, v_det_saturatingElem_eq_one hb']

/-- Let E be a CM field with Weil data and `b` an element of `GL_ι(𝔸_f)`. Let `Δ_f b` = χ_f(det u),
where u is the chosen matrix with uÔ^ι = Ô^ι ∩ b⁻¹Ô^ι, `χ_f = υ |·|^(-1/2)` on finite ideles
(extended by 1 at infinity), and υ is the splitting character of the Weil data. The product of `Δ_f`
at the conjugate transpose of `b⁻¹` and `Δ_f b` is `‖Δ_f b‖ ^ 2` times the complex conjugate of
`χ_f (det b)`. -/
lemma glMultiplier_star_inv_mul :
    glMultiplier (star b⁻¹) * glMultiplier b = ‖glMultiplier b‖ ^ 2 * conj (chiFin b.det) := by
  rw [glMultiplier_star, glMultiplier_inv, map_mul, mul_assoc, Complex.conj_mul', mul_comm]

/-- Let `b` in `GL_ι(𝔸_f)` be `1` away from the place `w`, and let `y` saturate the component of
`b` at `w` over `O_w`, so that `det y` has order `n = -log (v (det y))`, which is not negative.
Then `Δ_f b = (υ.atUniformizer w * √q) ^ n`, where `υ.atUniformizer w` is the value of `υ` at a
uniformiser of `w` and `q = w.q` is the size of the residue field. -/
lemma glMultiplier_eq_pow_of_local {y : (Matrix ι ι (LocField w))ˣ}
    (h_away : ∀ x : FinPlace E, x ≠ w → b.map (evalAt x) = 1)
    (h_sat : IsSaturating (LocInt w).matrix (b.map (evalAt w)) y) :
    glMultiplier b = (υ.atUniformizer w * √w.q) ^ (-(v y.val.det).log).toNat := by
  set n : ℕ := (-(v y.val.det).log).toNat
  -- The determinant of the chosen matrix has the valuations of the idele that is ϖ_w ^ n at w
  -- and 1 elsewhere.
  have h_val (x : FinPlace E) :
      v ((det (saturatingElem b).val).val x) = v ((locIdele w (uniformizer w) ^ n).val x) := by
    obtain rfl | hx := eq_or_ne x w
    · have h_le : v y.val.det ≤ 1 := (v.mem_integer_iff _).1 (IsIntMatrix.det_mem h_sat.val_mem)
      simp [h_sat.v_det_saturatingElem, n, det_ne_zero, WithZero.log_le_iff_le_exp, h_le]
    · simpa [hx] using v_det_saturatingElem_eq_one (h_away x hx)
  -- At the local idele of ϖ_w the character `χ_f` has the value `υ(ϖ_w) √q_w`, as |ϖ_w|⁻¹ = q_w.
  have h_norm : ‖(uniformizer w).val‖⁻¹ = w.q := by simp [norm_locField_eq_q_zpow]
  have h_unif : chiFin (locIdele w (uniformizer w)) = υ.atUniformizer w * √w.q := by
    change υ.atUniformizer w * (↑√(ideleAbs (locFullIdele w (uniformizer w))))⁻¹ = υ.atUniformizer w
      * √w.q
    rw [ideleAbs_locFullIdele, ← h_norm, Real.sqrt_inv, Complex.ofReal_inv]
  rw [glMultiplier, chiFin_congr h_val, map_pow, h_unif]

omit [WeilData E] in
/-- Let `g`, `u` be invertible `ι × ι` matrices over the finite adeles `𝔸f E`, with `u` saturating
`g` over integral matrices (`New.IsSaturating`): `u` and `g u` have entries in `Ô`, and
`u⁻¹ = l + m g` for some matrices `l`, `m` over `Ô`. Then the vectors `x` of the lattice `Ô^ι`
(`New.stdLattice`) with `g x` in `Ô^ι` are exactly those with `u⁻¹ x` in `Ô^ι`, that is,
`Ô^ι ∩ g⁻¹ Ô^ι = u Ô^ι`. -/
lemma IsSaturating.setOf_mulVec_mem_stdLattice (h : IsSaturating (Ô E).matrix g u) :
    {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      u⁻¹.val.mulVec ⁻¹' stdLattice E ι := by
  ext x
  refine ⟨fun ⟨hgx, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨-, -, l, hl, m, hm, hlm⟩ := h
    have h_eq : u⁻¹.val *ᵥ x = l *ᵥ x + m *ᵥ g.val *ᵥ x := by rw [hlm, add_mulVec, mulVec_mulVec]
    rw [Set.mem_preimage, h_eq]
    exact add_mem (IsIntMatrix.mulVec hl hx) (IsIntMatrix.mulVec hm hgx)
  · have h_gx : (g.val * u.val) *ᵥ u⁻¹.val *ᵥ x ∈ stdLattice E ι :=
      IsIntMatrix.mulVec h.mul_val_mem hx
    have h_x : u.val *ᵥ u⁻¹.val *ᵥ x ∈ stdLattice E ι := IsIntMatrix.mulVec h.val_mem hx
    exact ⟨by simpa using h_gx, by simpa using h_x⟩

/-- For `g` in `GL_ι(𝔸_f)` with multiplier `Δ_f g` (`New.glMultiplier`), the set of `x` in `Ô^ι`
with `g x` in `Ô^ι` has volume `(‖Δ_f g‖ ^ 2)⁻¹` for `New.latticeMeasure`, the Haar measure giving
the lattice `Ô^ι` mass one. -/
lemma latticeMeasure_inter_eq_glMultiplier :
    (latticeMeasure E ι).real {x : ι → 𝔸f E | g *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} =
      (‖glMultiplier g‖ ^ 2)⁻¹ := by
  -- The set is `u • stdLattice E ι` for a saturating `u`, so its volume is `|det u|`.
  obtain ⟨u, h⟩ := IsSaturating.exists_isSaturating g
  rw [Measure.real, h.setOf_mulVec_mem_stdLattice, h.glMultiplier_eq,
    ← Measure.map_apply (by fun_prop) isOpen_stdLattice.measurableSet, map_mulVec_haar_finAdele]
  -- Both sides are `|det u|`: the modulus of `χ_f` is `|·|^(-1/2)`.
  simp [chiFin, finIdeleAbs, Circle.norm_coe]

/-! ### The multiplier on the finite unitary group -/

/-- For g in the finite adelic unitary group, Δ_f(g) is `New.glMultiplier` of its underlying
invertible matrix. -/
def finMultiplier (g : Gf E ι) : ℂ := glMultiplier g.val

/-- Let `g` be in the finite adelic unitary group `Gf E ι`, that is, `g` is in `GL_ι(𝔸_f)` with
`gᴴ g = 1`. The multiplier `Δ_f` (`finMultiplier`, which is `glMultiplier` of the underlying matrix)
satisfies `Δ_f g⁻¹ = conj (Δ_f g)`, the complex conjugate of `Δ_f g`. -/
lemma finMultiplier_inv (g : Gf E ι) : finMultiplier g⁻¹ = conj (finMultiplier g) := by
  -- The inverse of a unitary matrix is its conjugate transpose.
  have h_inv : g⁻¹.val = star g.val := Units.ext (U.inv_val_eq_conjTranspose g)
  rw [finMultiplier, h_inv, glMultiplier_star, finMultiplier]

/-- The multiplier is `1` on the stabiliser `stdLevel E ι` of the standard lattice. -/
lemma finMultiplier_eq_one_of_mem {k : Gf E ι} (hk : k ∈ stdLevel E ι) : finMultiplier k = 1 := by
  have h_sat : IsSaturating (Ô E).matrix k.val 1 := .of_mem (mem_stdLevel.1 hk)
  simp [finMultiplier, h_sat.glMultiplier_eq]

lemma finMultiplier_ne_zero (g : Gf E ι) : finMultiplier g ≠ 0 := (chiFin.toHomUnits _).ne_zero

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] in
lemma Gf.finIdeleAbs_det (g : Gf E ι) : finIdeleAbs g.val.det = 1 := by
  have h_det : (g.val.det : 𝔸f E) ∈ unitary (𝔸f E) := (U.det (by simp) g).prop
  -- The idele with finite part `det g` is `1` at the infinite places, so it is unitary too.
  exact ideleAbs_eq_one_of_mem_unitary ⟨Prod.ext ((mul_one _).trans (star_one _)) h_det.1,
    Prod.ext ((one_mul _).trans (star_one _)) h_det.2⟩

/-- Let E be a CM field with Weil data, S a set of finite places disjoint from its conjugate S̄, and
g an element of the finite adelic unitary group G_f (matrices g in GL_ι(𝔸_f) with gᴴg = 1) whose
component is 1 at every place outside S ∪ S̄. Let `a = cutGL _ g` be the invertible matrix equal to
g at the places of S and to 1 elsewhere. Then `finMultiplier g` (that is, Δ_f of g viewed in
GL_ι(𝔸_f)) equals |Δ_f(a)|² · conj χ_f(det a), where Δ_f(h) = `glMultiplier h` is χ_f(det u) for a
matrix u with uÔ^ι = Ô^ι ∩ h⁻¹Ô^ι, and χ_f = υ|·|^(-1/2) is `New.chiFin`, with υ the splitting
character of the Weil data. -/
lemma finMultiplier_eq_of_supportedOn {S : Set (FinPlace E)} (hS : Set.IsConjDisjoint S)
    {g : Gf E ι} (hg : g ∈ Gf.supportedOn ι S) :
    let a : GL ι (𝔸f E) := cutGL (idem_mul_self S) g.val
    finMultiplier g = ‖glMultiplier a‖ ^ 2 * conj (chiFin a.det) := by
  classical
  -- `g = star a⁻¹ * a`, where `a` lives above `S` and `star a⁻¹` above the conjugate places.
  intro a
  have h_disj (w : FinPlace E) (hw : w ∈ S) : star w ∉ S := Set.disjoint_left.1 hS hw
  have h_a (w : FinPlace E) : a.map (evalAt w) = if w ∈ S then g.atPlace w else 1 :=
    map_evalAt_cutGL w S _
  -- Unitarity determines `g` at `w` from `g` at `star w`.
  have h_star (w : FinPlace E) :
      (star a⁻¹).map (evalAt w) = if star w ∈ S then g.atPlace w else 1 := by
    by_cases hw : star w ∈ S <;> simp [h_a, hw, Units.ext_iff, evalAt_star_GL (star_star _),
      g.atPlace_star (star_star w), -star_inv, -coe_units_inv]
  have h_supp (w : FinPlace E) : (star a⁻¹).map (evalAt w) = 1 ∨ a.map (evalAt w) = 1 := by
    grind
  have h_eq : g.val = star a⁻¹ * a := by
    refine GL_ext_evalAt fun w ↦ ?_
    change g.atPlace w = (star a⁻¹ * a).map (evalAt w)
    rw [map_mul, h_star, h_a]
    by_cases hw : w ∈ S <;> simp +contextual [hw, h_disj, Gf.mem_supportedOn.1 hg]
  rw [finMultiplier, h_eq, glMultiplier_mul_of_map_evalAt_eq_one h_supp, glMultiplier_star_inv_mul]

end New

namespace New.stdLattice

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FiniteCocycle
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.measureSpaceU
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite cocycle as a finite Gauss sum, and its triviality

This file treats the matrix action of the finite unitary group `New.Gf` on the finite Heisenberg
datum `New.stdLattice.finHeisenberg` of vectors `ι → 𝔸f E`, with vacuum `New.stdLattice.finVac` and
multiplier `New.finMultiplier`. We write `Ô` for `New.Ô E`, `ψ₀` for
`New.stdLattice.selfDualAddChar E`, `x* y` for `star x ⬝ᵥ y`, and `c₀` for `WeilData.traceOne`.
The double integral in the resulting cocycle is a finite Gauss sum, and the cocycle equals `1`.

## Main definitions and results

* `New.stdLattice.exists_gauss_sum_finProjAction`: the double integral in the cocycle is a Gauss sum
  over a finite module over `New.Ô`, the ring of integral finite adeles.
* `New.stdLattice.mem_cocycleRadical`: the cocycle is `1` at all `g` and `s`.
* `New.finAction`: the same action with cocycle `1`, as used for the adelic Weil representation.

Notions from other files:
* `New.WeilData`: Weil data on a CM field E: ȷ in E with ȷ = −ȷ̄, a finite idele α for which Ô is
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu), and a splitting character υ.
* `New.Heisenberg.IsVacuum`: a vacuum for β and μ is a continuous, integrable, even, real function e
  with e(0) = 1 and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x).
* `New.Heisenberg.MultiplierAction`: an action of G on W that preserves β and μ. It comes with a
  continuous multiplier Δ: G → ℂ such that Δ(1) = 1, Δ(g⁻¹) = conj Δ(g) and Δ(g)Δ(h)Δ((gh)⁻¹) ∬
  e(hx)e(ghy)β(x,y)e(x+y) = c(g,h).
* `New.stdLattice.finVac`: the function `ψ₀ (c₀ x* x / 2)` on the lattice `Ô ^ ι` and `0` off it.
* `New.finMultiplier`: for g in `New.Gf`, Δ_f(g) = χ_f(det u) with uÔ^ι = Ô^ι ∩ g⁻¹Ô^ι and
  χ_f = υ|·|^(−1/2).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.stdLattice

/-!
## The finite cocycle as a finite Gauss sum

The vacuum `New.stdLattice.finVac` vanishes off the standard lattice. So the integrand of the double
integral that defines the cocycle lives on a compact module, where it is invariant under an open
submodule.
-/

section FiniteCocycle

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Function

universe u_1 u_2

variable {E : Type u_1} {ι : Type u_2} [Field E] [CMType E]
  [WeilData E] [Fintype ι] [DecidableEq ι]

/-- The matrix action of the finite unitary group on the finite Heisenberg datum (β x y = ψ₀(y*
x / 2); vacuum `finVac` = ψ₀(c₀ x* x / 2) on Ô^ι and `0` off it; `latticeMeasure` the Haar measure
giving Ô^ι mass one), with multiplier `New.finMultiplier`, paired with its cocycle
`finProjAction.1`, for which the cocycle identity holds by definition. -/
noncomputable def finProjAction :
    Σ c : Gf E ι → Gf E ι → ℂ,
      (finHeisenberg E ι).MultiplierAction (latticeMeasure E ι) finVac (Gf E ι) c where
  fst g h :=
    finMultiplier g * finMultiplier h * finMultiplier (g * h)⁻¹ *
      ∫ x : ι → 𝔸f E, ∫ y : ι → 𝔸f E, finVac (h • x) * finVac ((g * h) • y) * (finHeisenberg E ι).β
        x y *
        finVac (x + y) ∂latticeMeasure E ι ∂latticeMeasure E ι
  snd :=
    { beta_smul := by simp [finHeisenberg, HSMul.hSMul, SMul.smul]
      -- `g` scales Haar measure by the inverse idele norm of its determinant, which is `1`.
      measurePreserving g :=
        ⟨by fun_prop, (map_mulVec_haar_finAdele ..).trans (by simp [g.finIdeleAbs_det])⟩
      Δ := finMultiplier
      continuous_delta := by
        -- `finMultiplier` is invariant under right translation by the open subgroup `stdLevel E ι`.
        refine (isLocallyConstant_of_eventually_mul
          ((isOpen_stdLevel.eventually_mem (one_mem _)).mono fun k hk g ↦ ?_)).continuous
        simpa using! glMultiplier_mul_of_mem g (one_mem _) hk
      Δ_one := finMultiplier_eq_one_of_mem (one_mem (stdLevel E ι))
      Δ_inv := finMultiplier_inv
      cocycle _ _ := rfl }

open scoped _root_.Classical in
/-- The integrand of the double integral in the cocycle at `(g, s)`, made of the vacuum `finVac`
(ψ₀(c₀ x* x / 2) on Ô^ι, `0` off it) and the bicharacter `β` of `finHeisenberg`, is
`selfDualAddChar E (c̄₀ y* x)`, with `c₀ = traceOneAdele`, if `x + y`, `s x` and `g s y` lie in the
standard lattice, and `0` otherwise. -/
lemma cocycleIntegrand_eq (g s : Gf E ι) (x y : ι → 𝔸f E) :
    finVac (s • x) * finVac ((g * s) • y) * (finHeisenberg E ι).β x y * finVac (x + y) =
      if x + y ∈ stdLattice E ι ∧ s • x ∈ stdLattice E ι ∧ (g * s) • y ∈ stdLattice E ι then
        selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) else 0 := by
  -- The function `semichar` is invariant under unitary matrices and squares to `1` on the lattice.
  have h_smul (h : Gf E ι) (z : ι → 𝔸f E) : semichar (h • z) = semichar z := by
    simp [semichar, HSMul.hSMul, SMul.smul]
  split_ifs with h
  · obtain ⟨h_sum, hx, hy⟩ := h
    calc _ = semichar (s • x) * semichar ((g * s) • y) * (finHeisenberg E ι).β x y *
          semichar (x + y) := by simp [finVac, semichar, h_sum, hx, hy]
      _ = selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) *
        (semichar (x + y) * semichar (x + y)) := by
        rw [h_smul, h_smul, semichar_add, mul_assoc]
      _ = selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) := by
        rw [semichar_mul_self h_sum, mul_one]
  · simp only [finVac]
    grind

/-- Let `(x₁, x₂)` and `(y₁, y₂)` be pairs whose sums and whose images under `(s, g s)` lie in the
standard lattice, and which differ by lattice vectors. Then `selfDualAddChar E (c̄₀ x₂* x₁)` and
`selfDualAddChar E (c̄₀ y₂* y₁)` agree. -/
lemma selfDualAddChar_traceOne_dot_congr (g s : Gf E ι) {x₁ x₂ y₁ y₂ : ι → 𝔸f E}
    (hx : x₁ + x₂ ∈ stdLattice E ι) (hy : y₁ + y₂ ∈ stdLattice E ι)
    (hsx : s • x₁ ∈ stdLattice E ι) (hsy : s • y₁ ∈ stdLattice E ι)
    (hgsx : (g * s) • x₂ ∈ stdLattice E ι) (hgsy : (g * s) • y₂ ∈ stdLattice E ι)
    (hd₁ : -x₁ + y₁ ∈ stdLattice E ι) (hd₂ : -x₂ + y₂ ∈ stdLattice E ι) :
    selfDualAddChar E (star traceOneAdele * star y₂ ⬝ᵥ y₁) = selfDualAddChar E
      (star traceOneAdele * star x₂ ⬝ᵥ x₁) := by
  -- The pairing is unchanged when `s`, or `g * s`, is applied to both vectors.
  have h_fst' : star y₁ ⬝ᵥ (y₁ - x₁) ∈ Ô E := by
    rw [← star_mulVec_dotProduct_mulVec s, mulVec_sub]
    exact star_dotProduct_mem (sub_mem hsy hsx) hsy
  have h_snd' : star (y₂ - x₂) ⬝ᵥ x₂ ∈ Ô E := by
    rw [← star_mulVec_dotProduct_mulVec (g * s), mulVec_sub]
    exact star_dotProduct_mem hgsx (sub_mem hgsy hgsx)
  -- The two pairings differ by a combination of these four integral ones.
  have h_diff : star y₂ ⬝ᵥ y₁ = star x₂ ⬝ᵥ x₁ +
      ((star (y₁ + y₂) ⬝ᵥ (-x₁ + y₁) - star y₁ ⬝ᵥ (y₁ - x₁)) +
        (star (-x₂ + y₂) ⬝ᵥ (x₁ + x₂) - star (y₂ - x₂) ⬝ᵥ x₂)) := by
    simp [neg_add_eq_sub]
    ring
  refine selfDualAddChar_congr 0 (mul_mem (star_mem_Ô traceOneAdele_mem)
    (add_mem (sub_mem (star_dotProduct_mem hd₁ hy) h_fst')
      (sub_mem (star_dotProduct_mem hx hd₂) h_snd'))) ?_
  rw [h_diff, mul_add, star_zero, add_zero, add_zero]

/-- The pairs `(x, y)` of finite adelic vectors such that `x + y`, `s x` and `g s y` lie in the
lattice `Ô^ι`, as an `Ô E`-submodule. The integrand of the cocycle at `(g, s)` lives on it
(`New.stdLattice.cocycleIntegrand_eq`). -/
def cocycleSubmodule {E : Type u_1} [Field E] [NumberField E] [IsCMField E]
    (g s : Gf E ι) : Submodule (Ô E) ((ι → 𝔸f E) × (ι → 𝔸f E)) :=
  (intVectors (Ô E) ι).comap (.coprod 1 1) ⊓
    ((intVectors (Ô E) ι).comap (s.1.1 • .id)).prod ((intVectors (Ô E) ι).comap ((g * s).1 • .id))

/-- For the square of the Haar measure `latticeMeasure E ι`, which gives Ô^ι mass one, the pairs
`(x, y)` in `Ô^ι × Ô^ι` that lie in `cocycleSubmodule g s` (that is, `x + y`, `s x` and `g s y` are
again in `Ô^ι`) have volume `(‖Δ s‖ ^ 2)⁻¹ * (‖Δ (g * s)‖ ^ 2)⁻¹`, with `Δ = finMultiplier`. -/
lemma measureReal_prod_inter_cocycleSubmodule (g s : Gf E ι) :
    ((latticeMeasure E ι).prod (latticeMeasure E ι)).real
        (((intVectors (Ô E) ι).prod (intVectors (Ô E) ι)).toAddSubgroup ∩
          (cocycleSubmodule g s).toAddSubgroup) =
      (‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ := by
  -- On pairs of lattice vectors the condition on the sum is automatic, so the set is a product.
  have h_set : (SetLike.coe ((intVectors (Ô E) ι).prod (intVectors (Ô E) ι)).toAddSubgroup ∩
      (cocycleSubmodule g s).toAddSubgroup) =
      {x : ι → 𝔸f E | s.val.val *ᵥ x ∈ stdLattice E ι ∧ x ∈ stdLattice E ι} ×ˢ
        {y : ι → 𝔸f E | (g * s).val.val *ᵥ y ∈ stdLattice E ι ∧ y ∈ stdLattice E ι} :=
    Set.ext fun ⟨x, y⟩ ↦ ⟨fun ⟨⟨hx, hy⟩, _, hsx, hgsy⟩ ↦ ⟨⟨hsx, hx⟩, hgsy, hy⟩,
      fun ⟨⟨hsx, hx⟩, hgsy, hy⟩ ↦ ⟨⟨hx, hy⟩, add_mem hx hy, hsx, hgsy⟩⟩
  rw [h_set, measureReal_prod_prod, latticeMeasure_inter_eq_glMultiplier,
    latticeMeasure_inter_eq_glMultiplier, finMultiplier, finMultiplier]

/-- In the product of multipliers on the left of the Gauss sum identity
`New.stdLattice.exists_gauss_sum_finProjAction`, the volume factors
`(‖Δ s‖ ^ 2)⁻¹ * (‖Δ (g * s)‖ ^ 2)⁻¹` cancel against `Δ x * Δ x⁻¹ = ‖Δ x‖ ^ 2` for `x = s` and
`x = g * s`, with `Δ = finMultiplier`: only `Δ g` and the factor `z` remain. -/
lemma finMultiplier_mul_smul_mul_eq (g s : Gf E ι) (z : ℂ) :
    finMultiplier g * finMultiplier s * finMultiplier (g * s)⁻¹ *
        (((‖finMultiplier s‖ ^ 2)⁻¹ * (‖finMultiplier (g * s)‖ ^ 2)⁻¹ : ℝ) • z) *
          finMultiplier s⁻¹ * finMultiplier (g * s) = z * finMultiplier g := by
  have h_sq (x : Gf E ι) :
      ((‖finMultiplier x‖ : ℝ) : ℂ) ^ 2 = finMultiplier x⁻¹ * finMultiplier x := by
    rw [finMultiplier_inv, Complex.conj_mul']
  push_cast [Complex.real_smul, h_sq]
  field_simp [finMultiplier_ne_zero]

/-- The cocycle as a finite Gauss sum. For `g`, `s` in the finite unitary group there are a finite
module `Q` over the ring `Ô E` of integral finite adeles, in the larger of the universes `u_1` of
`E` and `u_2` of `ι`, and a function `γ` from `Q` to the finite adeles with the following
properties. Take the cocycle `c = finProjAction.1` of the matrix action of `Gf E ι` on the finite
Heisenberg datum, the multiplier `Δ = finMultiplier` (`glMultiplier` of the underlying invertible
matrix) and the character `ψ₀ = selfDualAddChar E`, z ↦ ψ_f(ȷαᾱz). Then (a)
`c g s * Δ s⁻¹ * Δ (g * s)` is the sum of `ψ₀ (γ q)` over `Q` times `Δ g`; and for all `t` in `Ô E`
and `q` in `Q`, (b) `γ (t • q)` and `star t * t * γ q` have the same value under `ψ₀`, and (c)
`t • q = 0` if the matrix `t • s⁻¹` has entries in `Ô E`. -/
lemma exists_gauss_sum_finProjAction (g s : Gf E ι) :
    ∃ (Q : ModuleCat.{max u_1 u_2} (Ô E)) (_ : Fintype Q) (γ : Q → 𝔸f E),
      -- (a) the cocycle is a sum over the finite module `Q`, up to values of `finMultiplier`
      finProjAction.1 g s * finMultiplier s⁻¹ * finMultiplier (g * s) =
        (∑ q : Q, selfDualAddChar E (γ q)) * finMultiplier g ∧
      ∀ (t : Ô E) (q : Q),
        -- (b) `γ` is hermitian-quadratic modulo the kernel of `selfDualAddChar E`
        selfDualAddChar E (γ (t • q)) = selfDualAddChar E (star (t : 𝔸f E) * t * γ q) ∧
        -- (c) `t` kills `Q` when `t • s⁻¹` is integral
        ((t : 𝔸f E) • ((s⁻¹ : Gf E ι) : Matrix ι ι (𝔸f E)) ∈ (Ô E).matrix → t • q = 0) := by
  -- The integrand is `ψ₀ ∘ F` on the compact module `M`, where it is constant on the cosets of
  -- `M ∩ (L × L)`, so the cocycle is a sum over the finite quotient `Q = M / (M ∩ (L × L))`.
  classical
  let L : Submodule (Ô E) (ι → 𝔸f E) := intVectors (Ô E) ι
  let M : Submodule (Ô E) ((ι → 𝔸f E) × (ι → 𝔸f E)) := cocycleSubmodule g s
  let F (p : (ι → 𝔸f E) × (ι → 𝔸f E)) : 𝔸f E := star traceOneAdele * star p.2 ⬝ᵥ p.1
  have hM : IsCompact (SetLike.coe M.toAddSubgroup) :=
    ((isCompact_stdLattice.preimage_smul s.1).prod (isCompact_stdLattice.preimage_smul (g * s).1))
      |>.inter_left (isCompact_stdLattice.isClosed.preimage continuous_add)
  have hL : IsOpen (SetLike.coe (L.prod L).toAddSubgroup) :=
    isOpen_stdLattice.prod isOpen_stdLattice
  have h_fin : Fintype (M.toAddSubgroup ⧸ (L.prod L).toAddSubgroup.addSubgroupOf M.toAddSubgroup) :=
    AddSubgroup.fintypeOfIndexNeZero (hM.relIndex_ne_zero_add hL)
  have h_integrand (x y : ι → 𝔸f E) : (SetLike.coe M.toAddSubgroup).indicator
    (selfDualAddChar E ∘ F) (x, y) =
      finVac (s • x) * finVac ((g * s) • y) * (finHeisenberg E ι).β x y * finVac (x + y) := by
    rw [cocycleIntegrand_eq, indicator_apply]
    congr 1
  -- Invariance: for `x`, `y` in `M` with `y - x` in `L × L`, the difference `F y - F x` is
  -- integral.
  have h_inv (x y : M.toAddSubgroup) (h : -x.1 + y ∈ (L.prod L).toAddSubgroup) :
      (selfDualAddChar E ∘ F) y = (selfDualAddChar E ∘ F) x := by
    obtain ⟨⟨x₁, x₂⟩, hx_sum, hx₁, hx₂⟩ := x
    obtain ⟨⟨y₁, y₂⟩, hy_sum, hy₁, hy₂⟩ := y
    obtain ⟨hd₁, hd₂⟩ := h
    exact selfDualAddChar_traceOne_dot_congr g s hx_sum hy_sum hx₁ hy₁ hx₂ hy₂ hd₁ hd₂
  refine ⟨.of _ (M ⧸ submoduleOf (L.prod L) M), h_fin, fun q ↦ F q.out, ?_, fun t q ↦ ⟨?_, ?_⟩⟩
  · let ν : Measure ((ι → 𝔸f E) × (ι → 𝔸f E)) := (latticeMeasure E ι).prod (latticeMeasure E ι)
    have h_int : IntegrableOn (selfDualAddChar E ∘ F) M.toAddSubgroup ν :=
      hM.integrableOn _ (continuous_selfDualAddChar.comp (by fun_prop))
    -- The double integral is the integral of `selfDualAddChar E ∘ F` over `M`, so a volume times a
    -- sum.
    simp_rw [finProjAction, ← h_integrand]
    have h_double :
        ∫ x : ι → 𝔸f E, ∫ y : ι → 𝔸f E, (SetLike.coe M.toAddSubgroup).indicator
          (selfDualAddChar E ∘ F) (x, y)
            ∂latticeMeasure E ι ∂latticeMeasure E ι =
          ν.real ((L.prod L).toAddSubgroup ∩ M.toAddSubgroup) •
            ∑ q : M.toAddSubgroup ⧸ (L.prod L).toAddSubgroup.addSubgroupOf M.toAddSubgroup,
              selfDualAddChar E (F q.out.1) := by
      rw [← integral_prod _ (h_int.integrable_indicator hM.measurableSet),
        integral_indicator hM.measurableSet, setIntegral_eq_finsum hM hL h_inv,
        finsum_eq_sum_of_fintype]
      rfl
    rw [h_double, measureReal_prod_inter_cocycleSubmodule g s]
    -- The sum over `Q` is by definition the sum over the quotient of additive groups.
    exact finMultiplier_mul_smul_mul_eq g s _
  · -- `t • q.out` represents `t • q`, and `F` is sesquilinear.
    refine (h_inv (t • q.out) (t • q).out
      ((Submodule.Quotient.eq' (submoduleOf (L.prod L) M)).1 (by simp))).trans ?_
    have h_sesq (p : (ι → 𝔸f E) × (ι → 𝔸f E)) : F (t • p) = star t.val * t * F p := by
      simp [F, Subring.smul_def]
      ring
    exact congrArg (selfDualAddChar E) (h_sesq q.out.1)
  · -- For `(x₁, x₂)` in `M`, `t • x₁ = (t • s⁻¹) (s x₁)` and `t • (x₁ + x₂)` lie in `L`.
    refine q.inductionOn fun x ht ↦ ?_
    have h_sx : s.val.val *ᵥ x.1.1 ∈ stdLattice E ι := x.2.2.1
    have h_fst : (t • x).1.1 ∈ L := by simpa [smul_mulVec] using! IsIntMatrix.mulVec ht h_sx
    have h_sum : (t • x).1.1 + (t • x).1.2 ∈ L := (t • x).property.1
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨h_fst, (add_mem_cancel_left h_fst).1 h_sum⟩

end FiniteCocycle

/-!
## Triviality of the finite cocycle

* `New.stdLattice.finProjAction_cocycle_eq_one_of_mem`: the cocycle at `(g, s)` is `1` when `s` lies
  in the stabiliser `New.stdLevel` of the standard lattice.

The `s` at which the cocycle is `1` for all `g` form a subgroup,
`New.Heisenberg.IsVacuum.cocycleRadical`. It contains `New.stdLevel`, so only `s` supported on one
pair of conjugate places remain. The cocycle has absolute value `1`, and
`New.stdLattice.exists_gauss_sum_finProjAction` turns it into a Gauss sum. At a split place `w`,
where one may assume `s⁻¹` integral at `w`, all terms of this sum are `1`. At a place fixed by
conjugation `New.eq_one_of_apply_apply_eq_neg` fixes the sign.
-/

section FiniteCocycleTrivial

open _root_.Complex _root_.NumberField _root_.GRHReadable.New.Gf _root_.ComplexOrder _root_.GRHReadable.New.WeilData _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [WeilData E]

/-- The finite cocycle is `1` at `(g, s)` when `s` lies in the stabiliser `New.stdLevel` of the
standard lattice. -/
lemma finProjAction_cocycle_eq_one_of_mem ⦃s : Gf E ι⦄ (hs : s ∈ stdLevel E ι) (g : Gf E ι) :
    finProjAction.1 g s = 1 := by
  -- As `s⁻¹` is integral, `1` kills the module `Q` of the Gauss sum: the sum is its one term `1`.
  obtain ⟨Q, _, γ, h_sum, h_smul⟩ := exists_gauss_sum_finProjAction g s
  have h_zero (q : Q) : q = 0 := by
    simpa using (h_smul 1 q).2 (by simpa using! hs.isIntMatrix_inv)
  have h_gauss : ∑ q : Q, selfDualAddChar E (γ q) = 1 := by
    rw [Fintype.sum_eq_single 0 fun q hq ↦ absurd (h_zero q) hq]
    simpa using (h_smul 0 0).1
  have h_mul : finMultiplier (g * s) = finMultiplier g := by
    simpa [finMultiplier] using glMultiplier_mul_of_mem g.val (one_mem _) hs
  simpa [h_gauss, h_mul, finMultiplier_eq_one_of_mem (inv_mem hs), finMultiplier_ne_zero] using
    h_sum

/-- For `a`, `s` supported on a split place `w` and its conjugate, `Δ a / Δ (a * s) / Δ s⁻¹` is
nonnegative, that is real and `≥ 0` in `ComplexOrder`, with `Δ = finMultiplier`: the phase of
`Δ x` is a character of the determinant of `x` at `w`. -/
lemma finMultiplier_div_nonneg_of_isSplit {w : FinPlace E} (hw : w.IsSplit) {a s : Gf E ι}
    (ha : a ∈ supportedOn ι {w}) (hs : s ∈ supportedOn ι {w}) :
    0 ≤ finMultiplier a / finMultiplier (a * s) / finMultiplier s⁻¹ := by
  let cut (x : Gf E ι) : GL ι (𝔸f E) := cutGL (idem_mul_self {w}) x.val
  have h_eq {x : Gf E ι} (hx : x ∈ supportedOn ι {w}) :
      finMultiplier x = ‖glMultiplier (cut x)‖ ^ 2 * starRingEnd ℂ (chiFin (cut x).det) :=
    finMultiplier_eq_of_supportedOn (by simp [hw]) hx
  have h_phase : chiFin (cut (a * s)).det * chiFin (cut s⁻¹).det = chiFin (cut a).det := by
    rw [← map_mul, ← map_mul, show cut (a * s) * cut s⁻¹ = cut a by simp [cut]]
  have h_ne (x : Gf E ι) : starRingEnd ℂ (chiFin (cut x).det) ≠ 0 :=
    star_ne_zero.2 (chiFin.toHomUnits _).ne_zero
  -- By `h_phase` the characters cancel, and squares of absolute values are left.
  rw [h_eq ha, h_eq (mul_mem ha hs), h_eq (inv_mem hs), ← h_phase, map_mul]
  field_simp [h_ne]
  positivity

/-- Let `x` be an element of the finite adelic unitary group `Gf E ι` (matrices g over the finite
adeles with gᴴg = 1) supported on an inert place `w`: `w` is fixed by conjugation, and `x` has
component 1 at every other place. If the residue field of `w` has `w.q = r ^ 2` elements, then the
multiplier Δ_f(x) (`New.finMultiplier`) is a power of `-r`, as the splitting character `υ` of the
Weil data is `-1` at the uniformiser. -/
lemma exists_finMultiplier_eq_neg_pow {w : FinPlace E} (hw : star w = w) {r : ℕ}
    (hr : r ^ 2 = w.q) {x : Gf E ι} (hx : x ∈ supportedOn ι {w}) :
    ∃ n : ℕ, finMultiplier x = (-(r : ℂ)) ^ n := by
  have h_away (u : FinPlace E) (hu : u ≠ w) : x.val.map (evalAt u) = 1 :=
    mem_supportedOn.1 hx u hu fun h_star ↦ hu (star_injective (h_star.trans hw.symm))
  obtain ⟨n, h_pow⟩ : ∃ n : ℕ, glMultiplier x.val = (υ.atUniformizer w * √w.q) ^ n :=
    ⟨_, glMultiplier_eq_pow_of_local h_away ((saturatingElem x.val).property.map_evalAt w)⟩
  have h_unif : υ.atUniformizer w * √w.q = -(r : ℂ) := by simp [υ_inert, hw, ← hr]
  exact ⟨n, by rw [finMultiplier, h_pow, h_unif]⟩

/-- Let `w = star w` be an inert place with `w.q = r ^ 2` residue field elements, `r ≡ 3` modulo
`4`. Let `Q` be a finite `Ô E`-module killed by `idem (star {w})ᶜ`, the idempotent that is `1` off
`w = star w` and `0` at it. Let `γ` be hermitian-quadratic modulo the kernel of the character
`selfDualAddChar E`. If `‖c‖ = 1` and `c * (-r) ^ k` is the Gauss sum of `γ` times `(-r) ^ m`,
then `c = 1`. -/
lemma eq_one_of_gauss_sum_of_inert {w : FinPlace E} (hw : star w = w) {Q : Type*}
    [AddCommGroup Q] [Module (Ô E) Q] [Fintype Q] {γ : Q → 𝔸f E}
    (h_smul : ∀ (t : Ô E) (q : Q),
      selfDualAddChar E (γ (t • q)) = selfDualAddChar E (star (t : 𝔸f E) * t * γ q))
    (h_kill : ∀ q : Q, (⟨idem (star {w})ᶜ, idem_mem_Ô (star {w})ᶜ⟩ : Ô E) • q = 0)
    {r : ℕ} (hr_sq : r ^ 2 = w.q) (hr_mod : r % 4 = 3) {k m : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (h_eq : c * (-(r : ℂ)) ^ k = (∑ q : Q, selfDualAddChar E (γ q)) * (-(r : ℂ)) ^ m) :
    c = 1 := by
  -- The sum is real: scaling by `normNegOne`, a unit of norm `-1`, permutes `Q` and conjugates the
  -- terms.
  have h_real : star (∑ q : Q, selfDualAddChar E (γ q)) = ∑ q : Q, selfDualAddChar E (γ q) := by
    simpa [h_smul, map_neg_eq_inv, inv_eq_conj, norm_selfDualAddChar, star_normNegOne_mul_self]
      using
      (normNegOne (E := E)).isUnit.smul_bijective.sum_comp (selfDualAddChar E ∘ γ)
  -- `Q` has no `2`-torsion: `t - 2` is `-2` at `w`, `-1` elsewhere, and `w.q = r ^ 2` is odd.
  let t : Ô E := ⟨idem (star {w})ᶜ, idem_mem_Ô _⟩
  have h_unit : IsUnit (t - 1 - 1) := by
    have h_odd : Odd w.q := hr_sq.subst (Odd.pow (Nat.odd_iff.2 (by omega)))
    have h_two : (2 : 𝓞 E) ∉ w.asIdeal :=
      w.isPrime.notMem_of_isCoprime_of_mem h_odd.coprime_two_right.cast w.asIdeal.absNorm_mem
    refine isUnit_Ô.2 fun u ↦ ?_
    obtain rfl | hu := eq_or_ne w u
    · have h_val : Valued.v (2 : LocField w) = 1 := by
        simpa [map_ofNat] using v_algebraMap_eq_one h_two
      norm_num [t, hw, h_val]
    · norm_num [t, star_injective.eq_iff' hw, hu.symm]
  have h_tors (q : Q) (hq : -q = q) : q = 0 :=
    h_unit.smul_eq_zero.1 (by simpa [t, h_kill, sub_smul, sub_eq_zero] using hq)
  -- Multiplication by `i` has square `-1` and norm `1`, so it preserves the terms of the sum. Its
  -- orbits off `0` have four points, so `eq_one_of_apply_apply_eq_neg` applies.
  obtain ⟨i, -, hi_sq, hi_star, -⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  let rot (q : Q) : Q := algebraMap (𝓞 E) (Ô E) i • q
  have h_rot_term (q : Q) : selfDualAddChar E (γ (rot q)) = selfDualAddChar E (γ q) := by
    simp [rot, h_smul, ← map_mul, ← coe_star_ringOfIntegers, hi_sq, hi_star]
  have h_rot_sq (q : Q) : rot (rot q) = -q := by simp [rot, ← map_mul, smul_smul, hi_sq]
  have h_mod : (-r : ℤ) ≡ 1 [ZMOD 4] := by grind [Int.ModEq]
  exact eq_one_of_apply_apply_eq_neg (F := fun q : Q ↦ selfDualAddChar E (γ q)) h_tors h_rot_sq
    h_rot_term
    (fun _ ↦ isOfFinOrder_ψf _) (by simpa using h_smul 0 0) h_real h_mod hc (by simpa using h_eq)

end FiniteCocycleTrivial

end New.stdLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.signMatrix_neg _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.U end GRHReadable.New.U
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

section FockSignProjections

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator

namespace New.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (u : USign ε)

/-- The principal minor of a matrix u on the indices of sign −1 is det(P₊ + P₋u), where
P₋ = 1 − P₊. -/
theorem principalMinor_sign_eq_det (u : Matrix ι ι ℂ) :
    principalMinor u (ε · = -1) = (posProj ε + (1 - posProj ε) * u).det := by
  -- The minor is `det (1 - D * (1 - u))`, with `D` the projection on the negative indices;
  -- since `D = 1 - P₊`, this matrix is `P₊ + (1 - P₊) * u`.
  have h_neg_proj : diagonal (fun i : ι ↦ if ε i = -1 then (1 : ℂ) else 0) = 1 - posProj ε := by
    ext i j
    rcases Int.units_eq_one_or (ε i) with h_sign | h_sign <;>
      simp [posProj, diagonal_apply, Matrix.one_apply, h_sign]
  rw [principalMinor_eq_det, h_neg_proj]
  congr 1
  noncomm_ring

/-- For u in the unitary group U(ε), the complex conjugate of the determinant of the block of u on
the indices of sign −1. -/
noncomputable def realMultiplier : ℂ := starRingEnd ℂ (principalMinor u (ε · = -1))

end New.Fock

end FockSignProjections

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

section FockAction

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder _root_.GRHReadable.New.U

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a bijection e : ι₁ ⊕ ι₂ ≃ ι with ε ∘ e = ε₁ ⊕ᵥ ε₂ (hypothesis he), the isomorphism
ℂ^ι₁ × ℂ^ι₂ ≅ ℂ^ι under which β of ε and the Gaussian are the products of those of ε₁, ε₂, packaged
as the structure `(realHeisenberg ε).OrthogonalSum`. -/
def realCoordSum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) :
    (realHeisenberg ε).OrthogonalSum (realHeisenberg ε₁) (realHeisenberg ε₂) realVac where
  equiv :=
    { (LinearEquiv.funCongrLeft ℂ ℂ e ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow
      ι₁ ι₂ (ℂ) (ℂ)).symm.toContinuousLinearEquiv with toFun x := (x.1 ⊕ᵥ x.2) ∘ e.symm }
  -- Both exponents are sums over `ι`, which split along `e` into sums over `ι₁` and `ι₂`.
  beta_equiv := by
    simp_all [← exp_add, ← e.sum_comp, funext_iff, dotProduct, signMatrix, realHeisenberg,
      mulVec_diagonal]
    grind
  vac_equiv := by
    simp [← exp_add, ← e.sum_comp, dotProduct, realVac]
    grind

/-- For g and h in U(ε), with k = g h, P₊ = `posProj ε` and T a function with
T(x) = P₊ + (1 − P₊) x, the product of the block matrices (T(h), 1 − P₊; 0, T(k⁻¹) k)ᴴ,
(P₊, P₊ − 1; 1, 1) and (1, 1; −T(h), −T(h) + T(g⁻¹) k) has determinant
`realMultiplier g * realMultiplier h * realMultiplier k⁻¹`. -/
lemma det_fromBlocks_mul_fromBlocks_eq_realMultiplier_mul {ε : ι → ℤˣ} (g h : USign ε)
    (T : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hT : ∀ x : Matrix ι ι ℂ, T x = posProj ε + (1 - posProj ε) * x) :
    (((T h).fromBlocks (1 - posProj ε) 0 (T ↑(g * h)⁻¹ * ((g * h : USign ε) : Matrix ι ι ℂ)))ᴴ *
        (posProj ε).fromBlocks (posProj ε - 1) 1 1 *
        fromBlocks 1 1 (-T h) (-T h + T ↑g⁻¹ * ((g * h : USign ε) : Matrix ι ι ℂ))).det =
      realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹ := by
  set k : USign ε := g * h
  -- The determinants of the three factors are `conj (det (T h) * det (T k⁻¹) * det k)`, `1` and
  -- `det (T g⁻¹) * det k`. Here `conj (det (T x)) = realMultiplier x`,
  -- `det (T x⁻¹) = realMultiplier x`, and `det k` has modulus one.
  have h_conj_det_T (x : USign ε) : starRingEnd ℂ (T x).det = realMultiplier x := by
    rw [hT, realMultiplier, principalMinor_sign_eq_det]
  have h_det_T_inv (x : USign ε) : (T ↑x⁻¹).det = realMultiplier x := by
    rw [hT, realMultiplier, ← principalMinor_coe_inv, principalMinor_sign_eq_det]
  have h_det_k : starRingEnd ℂ (k : Matrix ι ι ℂ).det * (k : Matrix ι ι ℂ).det = 1 := by
    simp [conj_mul', U.norm_det k]
  -- In the last two factors the Schur complements are `1` and `T g⁻¹ * k`.
  have h_middle : posProj ε - (posProj ε - 1) * 1 = 1 := by simp
  have h_last :
      -T h + T ↑g⁻¹ * (k : Matrix ι ι ℂ) - -T h * 1 = T ↑g⁻¹ * (k : Matrix ι ι ℂ) := by simp
  rw [det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁, det_fromBlocks_one₂₂,
    det_fromBlocks_one₁₁, h_middle, h_last, det_one, det_mul, det_mul]
  rw [Complex.star_def, map_mul, map_mul, h_conj_det_T h, h_conj_det_T k⁻¹, h_det_T_inv g]
  linear_combination (realMultiplier g * realMultiplier h * realMultiplier k⁻¹) * h_det_k

/-- The cocycle identity for the multiplier `realMultiplier`: for g and h in U(ε), the product
`realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹` times the double integral
∫∫ e(h x) e(g h y) β(x, y) e(x + y) dx dy is 1. Here e is the Gaussian `New.Fock.realVac`, β the
bicharacter of `New.Fock.realHeisenberg` ε, and both integrals are for `New.Fock.normalizedVolume`;
the double integral is a Gaussian integral on `ℂ^ι × ℂ^ι`. -/
lemma realMultiplier_mul_integral_eq_one {ε : ι → ℤˣ} (g h : USign ε) :
    realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹ *
      ∫ x : ι → ℂ, ∫ y : ι → ℂ, realVac (h • x) * realVac ((g * h) • y) * (realHeisenberg ε).β x y *
        realVac (x + y) ∂normalizedVolume ι ∂normalizedVolume ι = 1 := by
  -- The integrand is a Gaussian `exp (-z* A z)` in `z = (x, y)`, with `A` accretive. The
  -- Gaussian integral is `(det A)⁻¹`, and a factorisation of `A` into three block matrices gives
  -- `det A = realMultiplier g * realMultiplier h * realMultiplier (g * h)⁻¹`.
  set k : USign ε := g * h
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (h : Matrix ι ι ℂ) 0 0 (k : Matrix ι ι ℂ)
  let A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    ofReal 2⁻¹ • (Jᴴ * J + fromBlocks 1 (1 + signMatrix ε) (1 - signMatrix ε) 1)
  -- `A + Aᴴ = Jᴴ J + (1 1; 1 1)` is positive definite: `Jᴴ J` is positive definite as `J` is
  -- invertible, and `(1 1; 1 1)` is positive semidefinite.
  have hA_pos : A.IsAccretive := by
    have hA_add : A + Aᴴ = Jᴴ * J + (1 : Matrix ι ι ℂ).submatrix (id ⊕ᵥ id) (id ⊕ᵥ id) := by
      simp [A, J, ← ext_iff, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul,
        Matrix.one_apply]
      grind
    rw [IsAccretive, hA_add]
    exact (PosDef.conjTranspose_mul_self J
      (by simp [J, mulVec_injective_iff_isUnit])).add_posSemidef (PosSemidef.one.submatrix _)
  -- A factorisation of `A` into three block matrices, from the unitarity of `h` and `k`.
  let T (x : Matrix ι ι ℂ) : Matrix ι ι ℂ := posProj ε + (1 - posProj ε) * x
  have h_blocks :
      ofReal 2⁻¹ • fromBlocks ((h : Matrix ι ι ℂ)ᴴ * signMatrix ε * (h : Matrix ι ι ℂ)) 0 0
          (-((k : Matrix ι ι ℂ)ᴴ * signMatrix ε * (k : Matrix ι ι ℂ))) =
        ofReal 2⁻¹ • fromBlocks (signMatrix ε) 0 0 (-signMatrix ε) := by
    rw [mem_U.mp h.prop, mem_U.mp k.prop]
  have hA_factor :
      A = ((T h).fromBlocks (1 - posProj ε) 0 (T ↑k⁻¹ * (k : Matrix ι ι ℂ)))ᴴ *
          (posProj ε).fromBlocks (posProj ε - 1) 1 1 *
          fromBlocks 1 1 (-T h) (-T h + T ↑g⁻¹ * (k : Matrix ι ι ℂ)) := by
    -- The difference of the two sides is half of `diag (hᴴ ε h - ε, ε - kᴴ ε k) = 0`: expand both
    -- sides block by block, with `ε = P₊ - (1 - P₊)`, and compare the four blocks.
    linear_combination (norm :=
      (simp +zetaDelta [mul_sub, mul_add, add_mul, signMatrix_eq_posProj_sub, sub_mul,
         ← mul_assoc (posProj _) (posProj _), fromBlocks_conjTranspose, fromBlocks_multiply,
         mul_assoc, fromBlocks_smul, fromBlocks_add, sub_eq_zero]
       split_ands <;> module) ) h_blocks
  have hA_det : realMultiplier g * realMultiplier h * realMultiplier k⁻¹ = A.det := by
    rw [hA_factor]
    exact (det_fromBlocks_mul_fromBlocks_eq_realMultiplier_mul g h T fun x ↦ rfl).symm
  -- The Gaussian integral over `ι ⊕ ι → ℂ`, written as an iterated integral.
  have h_gauss : A.det * ∫ z : ι ⊕ ι → ℂ,
    cexp (-(star z ⬝ᵥ A *ᵥ z)) ∂normalizedVolume (ι ⊕ ι) = 1 := by
    simpa [field, mul_comm, hA_pos.det_ne_zero] using integral_gauss hA_pos 0
  let S : (realHeisenberg (ε ⊕ᵥ ε)).OrthogonalSum (realHeisenberg ε) (realHeisenberg ε) realVac :=
    realCoordSum (e := .refl _) (ε ⊕ᵥ ε).comp_id
  rw [S.integral_eq_integral_prod] at h_gauss
  rw [integral_prod _ (.of_integral_ne_zero (right_ne_zero_of_mul_eq_one h_gauss))] at h_gauss
  -- It remains to compare the integrands, which have the same exponent.
  have h_integrand (x y : ι → ℂ) :
      realVac (h • x) * realVac (k • y) * (realHeisenberg ε).β x y * realVac (x + y) =
        cexp (-(star (S.equiv (x, y)) ⬝ᵥ A *ᵥ S.equiv (x, y))) := by
    simp [S, A, J, field, realCoordSum, ← exp_add, fromBlocks_mulVec, star_mulVec_dotProduct,
      Function.star_sumElim, realVac, realHeisenberg, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_smul, fromBlocks_add, add_mulVec, smul_mulVec, sub_mulVec]
    ring_nf
  simpa only [h_integrand, hA_det] using h_gauss

/-- The linear action of the unitary group `U(ε)` on `ℂ^ι` preserves the bicharacter of
`New.Fock.realHeisenberg ε` and the measure. Its multiplier is `New.Fock.realMultiplier g`, the
conjugate of the determinant of the negative block of `g`, and its cocycle is trivial. -/
def realAction (ε : ι → ℤˣ) :
    (realHeisenberg ε).MultiplierAction (normalizedVolume ι) realVac (USign ε) where
  beta_smul := by simp [↓form_mulVec_mulVec, realHeisenberg]
  measurePreserving g := ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul g.1.det_ne_zero]⟩
  Δ := realMultiplier
  continuous_delta := by fun_prop [realMultiplier]
  Δ_one := by simp [realMultiplier]
  Δ_inv := by simp [↓principalMinor_coe_inv, realMultiplier]
  cocycle := realMultiplier_mul_integral_eq_one

end FockAction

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

attribute [local simp] _root_.GRHReadable.New.Fock.pi_normalizedVolume
lemma realMultiplier_blockU : realMultiplier (blockU u) = ∏ τ : T, realMultiplier (u τ) := by
  simp [realMultiplier]

end FockTensor

end New.Fock

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.measureSpaceU
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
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

namespace New

/-! ## The adelic Heisenberg datum as sum of its real and finite parts -/

section AdelicSum

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Prod _root_.Complex _root_.GRHReadable.New.stdLattice _root_.Real

variable (E : Type*) [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

/-- At an infinite place `w`, the component κ_w of the idele κ = `scaleIdele E` satisfies
conj κ_w · κ_w · 2π Im(Φ_w ȷ) = 1, where `Φ w` is the embedding of the CM type at `w` and ȷ is the
element `j` of the Weil data. -/
lemma WeilData.conj_scaleIdele_mul (w : InfinitePlace E) :
    starRingEnd ℂ ((scaleIdele E).val.1 w) * (scaleIdele E).val.1 w * (2 * π * (Φ w j).im) = 1 := by
  -- `scaleIdele` is real at `w`, the inverse square root of `2 * π * (Φ w j).im > 0`.
  simpa [val_scaleIdele_fst, field, ← ofReal_pow, pi_pos, im_pos, le_of_lt] using (im_pos w).ne'

/-- The sign function on pairs (infinite place, coordinate) that returns the sign of the
coordinate, ignoring the place. -/
abbrev realSigns : InfinitePlace E × n → ℤˣ := fun p ↦ s p.2

open scoped _root_.Classical in
/-- The isomorphism (y,z) ↦ κ·(y,z), κ = `scaleIdele E`, from complex coordinates y (indexed by
pairs (infinite place, index)) times finite adelic vectors z onto 𝔸^n. Along it the bicharacter β of
`adelicHeisenberg E s` and `New.vacuumFn` are the products of the real ones, for the signs
`realSigns E s`, and the finite ones. -/
def adelicSum :
    (adelicHeisenberg E s).OrthogonalSum (realHeisenberg (realSigns E s))
      (stdLattice.finHeisenberg E n)
      vacuumFn where
  -- Join the archimedean and the finite coordinates into adeles, and scale by `scaleIdele`.
  equiv.toAddEquiv :=
    { toFun y i := scaleIdele E * (fun w ↦ y.1 (w, i), y.2 i)
      invFun x := (fun p ↦ ((scaleIdele E)⁻¹ * x p.2).1 p.1, fun i ↦ ((scaleIdele E)⁻¹ * x i).2)
      left_inv y := by simp [-fst_mul, -snd_mul]
      right_inv x := by simp [-fst_mul, -snd_mul]
      map_add' x y := by simp [funext_iff, ← mul_add, -fst_mul, -snd_mul] }
  beta_equiv x y := by
    have conj_j (σ : E →+* ℂ) : -σ j = starRingEnd ℂ (σ j) := by
      simpa [star_j] using map_star_complex σ j
    -- Both sides are a complex exponential times a value of `ψf`. At an infinite place `w`,
    -- `Φ w j` is purely imaginary, and `conj_scaleIdele_mul` cancels `2π Im (Φ w j)` against
    -- `|scaleIdele|²`.
    simp [adelicHeisenberg, realHeisenberg, stdLattice.finHeisenberg, stdAddChar, fourierChar,
      stdForm, signMatrix,
      ← sum_sub_distrib, map_ofNat, ← sum_neg_distrib, re_eq_add_conj, sum_mul, mul_sum, dotProduct,
      mulVec_diagonal, fst_sum, snd_sum, val_scaleIdele_snd, sum_prod_type, sum_div, half,
      selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, im_eq_sub_conj, I_sq]
  vac_equiv y := by
    -- Both sides vanish unless `y.2` is integral; the Gaussians agree by `conj_scaleIdele_mul`.
    simp [vacuumFn, finVac, realVac, neg_div, mul_pow, ← conj_mul', mem_stdLattice,
      ↓sum_prod_type_right, val_scaleIdele_snd, mul_sum, dotProduct, sum_div, half,
        selfDualAddChar_apply]
    grind [conj_scaleIdele_mul, stdLattice.traceOneAdele]

variable {E s}

/-- Along `New.adelicSum` the matrix of `g` acts on the complex coordinates by the block diagonal
matrix `blockU g.1` of its infinite components `g.1 w`, and on the finite adelic vector by its
finite component `g.2`. -/
lemma adeleMatrix_mulVec_adelicSum (g : G E s) (y : (InfinitePlace E × n → ℂ) × (n → 𝔸f E)) :
    g.adeleMatrix *ᵥ (adelicSum E s).equiv y =
      (adelicSum E s).equiv ((blockU g.1).val.val *ᵥ y.1, g.2.val.val *ᵥ y.2) := by
  -- The first case is at the infinite places, the second is the finite component.
  ext <;> simp [adelicSum, mulVec, mul_left_comm, blockDiagonal, dotProduct, fst_sum, snd_sum,
    sum_prod_type, mul_sum]

end AdelicSum

/-!
## Multiplier, vacuum measure and action of the adelic unitary group

* `New.weilMultiplier`: the multiplier `Δ`, the product of the real ones `New.Fock.realMultiplier`
  and the finite one `New.finMultiplier`.
* `New.vacuumMeasure`, `New.isVacuum_vacuumFn`: a Haar measure on `𝔸 ^ n` for which
  `New.vacuumFn` is a vacuum.
* `New.adelicAction`: the action of `New.G E s` by matrices, with multiplier `Δ`.
-/

section AdelicAction

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.U _root_.NumberField _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (g : G E s)

set_option synthInstance.maxSize 999

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (g : G E s)

/-- The adelic unitary group `G E s` acts on 𝔸^n through `G.toUnitary`, by its matrix. -/
instance instDistribMulActionGForall𝔸 : DistribMulAction (G E s) (n → 𝔸 E) := .compHom _ toUnitary.toMonoidHom

@[simp]
lemma smul_eq_adeleMatrix_mulVec (x : n → 𝔸 E) : g • x = g.adeleMatrix *ᵥ x := rfl

instance instContinuousSMulGForall𝔸 : ContinuousSMul (G E s) (n → 𝔸 E) := by
  refine ⟨?_⟩
  simp
  fun_prop

end

end AdelicAction

end New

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

/-!
## Laws of theta functions

Convention: applying `f : 𝒮 V` to an adelic vector gives the theta function `f x = θ (ϱ x f)`, while
`f.1 x` is the value of the underlying integrable function.
-/

end
end GRHReadable
end


