-- Prove2me | Definitions.hex_c2.hex_3e.Def_GRHReadableT109
-- name    : GRHReadableT109
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:34:04.362127+00:00
-- url     : https://prove2.me/theorems/c23e8b93-3e0f-5cb8-aeef-4d6ee75b21e6
-- title:
--   Definitions bundle GRHReadableT109 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 67 declarations of that development: 10 definitions, 2 inductive types or structures, 3 instances and 52 theorems. The definitions and types are `GRHReadable.New.GL.IsDualIsometry`, `GRHReadable.New.GL.MixedCartanEmbedding`, `GRHReadable.New.GL.weylEvalAt`, `GRHReadable.New.GaugeLe`, `GRHReadable.New.PrimePadicIso.conj`, `GRHReadable.New.columnComplement`, `GRHReadable.New.evalClassReps`, `GRHReadable.New.fillingComplement`, `GRHReadable.New.mixedCartan`, `GRHReadable.New.mixedWeight`, `GRHReadable.New.rangeParabolic`, `GRHReadable.New.unipotentRadical`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.HeckeEigenforms`, `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.Adelic.AutomorphicForms.UnipotentRadical`, `Lib.Adelic.TraceFormula.KernelBound`, `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability`, `Lib.DiscreteSeries.Rigidity.KernelFixes`, `Lib.DiscreteSeries.Theta.LocalCorrespondence`, `Lib.GLn.Dual`, `Lib.General.LinearAlgebra.BlockEmbeddings`, `Lib.Weil.Construction.CanonicalTheta`, `Lib.Weil.DualPair.FiniteAction`, `New.Reduction.Lattices.TwistedLattice`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093` and `GRHReadableT094` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT130`, `GRHReadableT131`, `GRHReadableT132`, `GRHReadableT134`, `GRHReadableT139` and `GRHReadableT143`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_73.hex_3b.Def_GRHReadableT094

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

section WeightParameter

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

/-- Let L be a sequence of integers with L(p) − L(p+1) = 2κ_w(p+1) + 2 whenever p + 1 < N. If L
agrees with `New.hcParameter κ e N w` at one index q < N, then it agrees with it at every p < N.
That sequence is the decreasing parameter for rank N, and it has these same steps. -/
lemma hcParameter_eq_of_steps (w : Φ) (L : ℕ → ℤ)
    (h_step : ∀ p : ℕ, p + 1 < N → L p = L (p + 1) + 2 * κ w (p + 1) + 2) {q : ℕ} (hq : q < N)
    (h_agree : L q = hcParameter κ e N w q) :
    ∀ p : ℕ, p < N → hcParameter κ e N w p = L p := by
  -- `L` and `hcParameter κ e N w` have the same steps, so their difference is constant; it is `0`
  -- at `q`.
  have diff_const (p : ℕ) (hp : p < N) :
      L p - hcParameter κ e N w p = L 0 - hcParameter κ e N w 0 := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have h_row : diagramWeight (fun _ ↦ N) κ (w, p) =
          diagramWeight (fun _ ↦ N) κ (w, p + 1) + κ w (p + 1) := by
        rw [GL.diagramWeight_eq_succ_add, ite_eq_left hp]
      have h_param : hcParameter κ e N w p = hcParameter κ e N w (p + 1) + 2 * κ w (p + 1) + 2 := by
        grind [hcParameter]
      linarith [ih (Nat.lt_of_succ_lt hp), h_step p hp]
  intro p hp
  linarith [diff_const p hp, diff_const q hq]

variable [DecidableEq Φ]

/-! ### Positions in the decreasing order -/

/-- For an injective integer vector `a` indexed by `n`, every position `q < card n` in the
decreasing order of `a` is taken by some index. Here `decreasingPosition a i` counts the indices k
with a i < a k, so positions start at 0. -/
lemma exists_decreasingPosition_eq_of_injective {a : n → ℤ} (ha : a.Injective) {q : ℕ}
    (hq : q < Fintype.card n) : ∃ i : n, decreasingPosition a i = q := by
  obtain ⟨f, hf⟩ := exists_equiv_decreasingPosition ha
  exact ⟨f.symm ⟨q, hq⟩, by simp [(hf _).1]⟩

/-- If `x < a i`, then the number of entries of `a` that exceed `x` is larger than the position of
`i` in the decreasing order of `a`. -/
lemma decreasingPosition_lt_card_of_lt {a : n → ℤ} {i : n} {x : ℤ} (hx : x < a i) :
    decreasingPosition a i < #{k : n | x < a k} := by
  -- The indices `k` with `a i < a k` satisfy `x < a k`, and so does `i`.
  refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨i, by simp [hx], by simp⟩)
  exact monotone_filter_right _ fun k _ hk ↦ hx.trans hk

/-! ### Consequences of `New.IsHCParam` -/

end New

end WeightParameter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.HeckeEigenforms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

variable (e ρ χ) in
/-- For points `r c` of `G` indexed by the double cosets `c` in `e(Γ) \ G / K`, the linear map
sending a form `φ` of level `(K, χ)` to the family of its values `c ↦ φ (r c)`. -/
def evalClassReps [IsTopologicalGroup G] (r : DoubleCosets e.range K → G) :
    levelSpace (smoothFormRep e ρ) K χ →ₗ[ℂ] DoubleCosets e.range K → W :=
  ((funLeft ℂ W r).domRestrict (SmoothForm e ρ)).domRestrict (levelSpace (smoothFormRep e ρ) K χ)

variable (e ρ χ)
  [o : Fact (χ =ᶠ[nhds 1] 1)] -- `χ` is trivial near `1`
  [H : HasFiniteType e.range K] -- `K` is compact open, with finitely many classes and finite
                                -- stabilisers
  [i : Fact (Injective e)] -- `e` is injective

omit H i in
/-- Let `K` be an open subgroup of `G` and `χ` a character of `K` that is trivial near `1` (given as
a `Fact`). A function `f : G → W` on which each `k ∈ K` acts by right translation (`rightRegular`)
as multiplication by `χ k` is smooth, that is, has an open right stabiliser. -/
lemma mem_smoothFunctions_of_eigen [IsTopologicalGroup G] (hK : IsOpen (K : Set G)) {f : G → W}
    (hf : ∀ k : K, rightRegular ℂ G W k f = χ k • f) :
    f ∈ (smoothFunctions ℂ).toSubmodule := by
  -- The elements of `K` near `1` have `χ k = 1`, so they fix `f`; and `K` is open in `G`.
  have h_fix : ∀ᶠ k : K in nhds 1, (k : G) ∈ rightStabilizer f := by
    filter_upwards [o.out] with k (hk : χ k = 1) g
    simpa [hk] using congrFun (hf k) g
  exact (rightStabilizer f).isOpen_of_mem_nhds (hK.isOpenMap_subtype_val.nhds_le 1 h_fix)

/-! ### Forms supported on one class -/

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
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

/-- The extension to the finite adeles of an embedding `σ : E →+* ℂ_[p]` maps a unitary point that
is integral above `p` to an integral matrix with integral inverse. -/
lemma adeleExtension_mem_intGL (σ : E →+* ℂ_[p]) {k : Gf E n} (hk : k ∈ integralAbove n p) :
    GeneralLinearGroup.map (adeleExtension σ) k.val ∈ intGL n valuation.integer := by
  -- The place induced by `σ` lies above `p`, so the component of `k` there is an integral `k'`.
  obtain ⟨k', hk'⟩ : k.atPlace (placeOfEmb σ) ∈ intGL n (LocInt (placeOfEmb σ)).toSubring :=
    mem_localLevel.1 hk _ (natCast_mem_placeOfEmb σ)
  -- The extension of `σ` to the completion preserves the order of values, hence integrality.
  have h_int (x : LocField (placeOfEmb σ)) (hx : x ∈ (LocInt (placeOfEmb σ)).toSubring) :
      placeOfEmbExtension σ x ∈ valuation.integer :=
    (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one.mpr hx
  -- The extension to the adeles factors through the component at the induced place.
  change GeneralLinearGroup.map (placeOfEmbExtension σ) (k.atPlace (placeOfEmb σ)) ∈ _
  rw [← hk']
  exact ⟨GeneralLinearGroup.map (RingHom.restrict _ _ _ h_int) k', rfl⟩

variable (p) in
/-- Weak approximation above `p`: for finite adelic points `g`, `d` there is a rational point `γ` of
the definite space `V` (by default the standard one), embedded by `V.embFin`, such that `γ g` and
`d (γ g) d⁻¹` are integral at all primes above `p`. -/
lemma exists_mul_mem_integralAbove (V : Space E n 1 := stdSpace E n) :
    ∃ γ : U V.J,
      V.embFin γ * g ∈ integralAbove n p ∧
      d * (V.embFin γ * g) * d⁻¹ ∈ integralAbove n p := by
  -- The `x` with `x g` and `d x g d⁻¹` integral at all places form a nonempty open set. By weak
  -- approximation it contains some `γ h` with `γ` rational and `h` trivial above `p`.
  have h_open : IsOpen {x : Gf E n | x ∈ stdLevel E n ∧ d * x * d⁻¹ ∈ stdLevel E n} :=
    isOpen_stdLevel.inter (isOpen_stdLevel.preimage_of_continuous (f := (d * · * d⁻¹)))
  obtain ⟨⟨⟨_, γ, rfl⟩, h, hh⟩, h_int, h_conj⟩ :=
    (V.weak_approximation (finite_natCast_mem p)).exists_mem_open
      (h_open.preimage (continuous_snd.mul_const g)) ⟨(1, g⁻¹), by simp⟩
  -- The finite component of the product of `γ` and `(1, h)` is `V.embFin γ * h`.
  replace h_int : V.embFin γ * h * g ∈ stdLevel E n := by simpa [embFin] using h_int
  replace h_conj : d * (V.embFin γ * h * g) * d⁻¹ ∈ stdLevel E n := by simpa [embFin] using h_conj
  have h_triv : ∀ w : FinPlace E, ↑p ∈ w.1 → h.atPlace w = 1 := by simpa [Gf.trivialOn] using hh
  refine ⟨γ, mem_localLevel.2 fun w hw ↦ ?_, mem_localLevel.2 fun w hw ↦ ?_⟩
  · simpa [h_triv w hw] using mem_stdLevel_iff.1 h_int w
  · simpa [h_triv w hw] using mem_stdLevel_iff.1 h_conj w

variable [ι : PadicPlace p] {ξ : WeylIndex n κ → ℂ}

/-- The gauge is homogeneous for the absolute value of scalars under `ι`. -/
lemma weylGauge_smul (c : ℂ) : weylGauge κ e g (c • ξ) = ‖ιₚ c‖ * weylGauge κ e g ξ := by
  have h_comp : ιₚ ∘ (c • ξ) = ιₚ c • (ιₚ ∘ ξ) := funext fun i ↦ map_mul ιₚ c (ξ i)
  simp [weylGauge, h_comp, mulVec_smul, norm_smul]

/-! ### Integral forms -/

/-- The algebraic form `φ` (with `φ.val (γ g)` equal to `γ` acting on `φ.val g` for rational `γ`) is
bounded by `c` at `d`: for every `g`, the gauge of `φ g` at `g * d` is at most `c`. -/
def GaugeLe (c : ℝ) (φ : AlgForm (E := E) n κ e) : Prop :=
  ∀ g : Gf E n, weylGauge κ e (g * d) (φ.val g) ≤ c

/-- The stabiliser of the standard lattice is integral at every set `S` of finite places. -/
lemma stdLevel_le_localLevel {S : Set (FinPlace E)} : stdLevel E n ≤ localLevel n S := fun _ hk ↦
  mem_localLevel.2 fun w _ ↦ mem_stdLevel_iff.1 hk w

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
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decay, tail bounds and the L² model of the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient. Norms of matrices are
operator norms on Euclidean space, and `a_g = New.blockDiagPart ε g` is the block diagonal part of
`g`. When `l` has gap `h`, Fischer's inequality gives `|c_λ(g)|² |det a_g|^h ≤ 1`, and the lower
bound `(‖g‖/2)² ≤ |det a_g|` turns this into polynomial decay of `c_λ`. The decay yields the
realisation of the module `U(𝔤)c_λ` in `L²(G)`. The file also gives explicit Lipschitz and tail
estimates for `l` with a big gap (`New.HCParam.HasLargeGap`) and entries bounded by `L`. Their
constants are polynomial in `L`.

## Main definitions and results

* `New.DiscreteSeries.norm_dsCoeff_le_pow`: if `l` has gap `h` (`New.HCParam.HasGap`) and `n` is
  nonempty, then |c_λ(g)| ≤ (2/‖g‖)^c for natural numbers c ≤ h.
* `New.HCParam.DsModule`, `New.HCParam.dsAction`, `New.HCParam.dsGenerator`: the module, its
  `gl n`-action by right derivatives, and its generator, which is `K`-highest by
  `New.isKHighest_dsGenerator`.
* `New.exists_smear_dsCoeffSmooth_eq`: every element of the module is an average
  ∫ α(y⁻¹) c_λ(g y) dy against a bump function α (a smearing of c_λ). This gives the decay bound
  `New.HCParam.HasLargeGap.exists_decay_bound`.
* `New.dsCoeff_schur_orthogonality`: Schur's product formula with the formal degree
  `New.HCParam.formalDegree`.
* `New.HCParam.HasLargeGap.toL2`: the embedding in `L²(G)`. The action is the derivative of right
  translation (`New.HCParam.HasLargeGap.isDerivedAction_toL2`), and each function is its own matrix
  coefficient against the generator
  (`New.HCParam.HasLargeGap.inner_toL2_dsGenerator_rightRegularL2`).
* `New.HCParam.HasLargeGap.isUnitaryCasimirGe`: the induced inner product is invariant, and the
  Casimir operator is at least `New.HCParam.casimirValue l`.

Notions from other files:
* `New.HCParam.IsKHighest`: a vector x of a gl_n-module is K-highest of weight ν if each E_aa acts
  on it by ν_a and the compact raising operators kill it.
* `New.HCParam.dsCoeff`: the function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to `n − 1` mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the Haar measure normalised by the compact dual.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` and `Lib.DiscreteSeries.CuspKernel` for sources.
-/

noncomputable section

/-! ## Right translation on L²(U(diag ε)) as a unitary representation -/

/-!
## The module U(𝔤)c_λ and its L² model

Conventions: `New.HCParam.HasLargeGap l A` is gap `500 n³ + A`; `K = U(diag ε) ∩ U(n)`; `casimirK 1`
(all signs equal) is the Casimir operator `Ω = ∑ E_ab E_ba` of `gl n`.
-/

section SchurOrthogonality

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.GlModule _root_.InnerProductSpace _root_.Real _root_.Matrix.Norms.L2Operator _root_.Submodule _root_.MeasureTheory.Lp _root_.Real.Lp _root_.MeasureTheory.Lp.simpleFunc _root_.MeasureTheory.MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

/-! ### The module generated by `c_λ` -/

/-! ### Smearing -/

variable [Nonempty n]

namespace HCParam.HasLargeGap

/-! ### Decay, integrability and the product formula -/

/-! ### The model in `L²` -/

/-- For signs `ε` with `n` nonempty and a parameter `l = 2λ` of gap `500 n³ + A`, let `y` be any
function in `U(𝔤) c_λ`, the module generated by `c_λ` under right derivatives inside the smooth
functions on `U(diag ε)`. Then `y` is its own matrix coefficient against the generator `c_λ`:
`⟪c_λ, R(g) y⟫ = y g` for every `g ∈ U(diag ε)`. Here both functions are placed in `L²(U(diag ε))`
by `toL2` (multiplication by `√deg_λ`), and `R` is right translation. -/
theorem inner_toL2_dsGenerator_rightRegularL2 (hg : l.HasLargeGap A) (y : l.DsModule)
    (g : USign ε) :
    ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g := by
  -- For `y = c_λ` this is Schur orthogonality; a general `y` is a smearing of `c_λ`.
  obtain ⟨β, hβ⟩ := exists_smear_dsCoeffSmooth_eq hg y
  have h_schur (u : USign ε) : ⟪hg.toL2 l.dsGenerator,
      rightRegularL2 (g * u) (hg.toL2 l.dsGenerator)⟫_ℂ = l.dsCoeff (g * u) := by
    simpa [hg.inner_toL2_rightRegularL2, -map_mul] using dsCoeff_schur_orthogonality hg 1 (g * u)
  rw [hg.rightRegularL2_toL2_eq_smear hβ, hg.inner_smear_rightRegularL2_toL2_dsGenerator]
  simp [← hβ, -map_mul, h_schur, inner_smul_right_eq_smul]

/-- For signs `ε` with `n` nonempty, let `l = 2λ` be a parameter with gap `500 n³ + A`
(`hg : l.HasLargeGap A`). Let `toL2` be the embedding f ↦ √(deg_λ)·f of the module `U(𝔤) c_λ`,
generated by `c_λ` under right derivatives, into `L²(U(diag ε))`. Then: the module action `dsAction`
is the derivative of the right regular representation along `toL2`; every `y` satisfies
`⟪toL2 c_λ, R(g) toL2 y⟫ = y(g)`; and `⟪toL2 y, R(x) toL2 z⟫ = deg_λ · ∫ z(g x) · conj(y(g)) dg`
over `U(diag ε)`, where `deg_λ` is the formal degree `formalDegree`. -/
theorem isDerivedAction_toL2_and_inner_toL2 (hg : l.HasLargeGap A) :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction ∧
    (∀ (y : l.DsModule) (g : USign ε),
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g) ∧
    ∀ (y z : l.DsModule) (x : USign ε), ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) :=
  ⟨hg.isDerivedAction_toL2, hg.inner_toL2_dsGenerator_rightRegularL2, hg.inner_toL2_rightRegularL2⟩

/-- The map `toL2` from `U(𝔤) c_λ` to `L²` is injective. -/
theorem toL2_injective (hg : l.HasLargeGap A) : Function.Injective hg.toL2 := by
  -- a function of `U(𝔤) c_λ` is a matrix coefficient of its image in `L²`
  intro y z h_eq
  ext g
  simp only [← hg.inner_toL2_dsGenerator_rightRegularL2, h_eq]

section Instances

variable [hg : l.HasLargeGap A]

/-- The norm that `U(𝔤) c_λ` inherits from `L²` through `toL2`. -/
instance instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule : NormedAddCommGroup l.DsModule := .induced _ _ hg.toL2 hg.toL2_injective

/-- The inner product that `U(𝔤) c_λ` inherits from `L²` through `toL2`. -/
instance instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule : InnerProductSpace ℂ l.DsModule := .induced hg.toL2

end Instances

/-- The generator `c_λ` has norm `1` for the norm pulled back from `L²` by `toL2`. -/
theorem norm_dsGenerator (hg : l.HasLargeGap A) : ‖l.dsGenerator‖ = 1 := by
  -- the inner product of the generator with itself is its value at `1`, which is `1`
  have h_sq : (‖hg.toL2 l.dsGenerator‖ : ℂ) ^ 2 = 1 := by
    simpa using hg.inner_toL2_dsGenerator_rightRegularL2 l.dsGenerator 1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast h_sq)

/-- Each value of a function in `U(𝔤) c_λ` is bounded by the norm of the function pulled back from
`L²` by `toL2`. -/
theorem norm_apply_le_norm (hg : l.HasLargeGap A) (y : l.DsModule) (g : USign ε) :
    ‖y.val.val g‖ ≤ ‖y‖ := by
  -- `y g` is a matrix coefficient against a unit vector, and `rightRegularL2` acts by isometries
  have h_norm : ‖hg.toL2 l.dsGenerator‖ = 1 := hg.norm_dsGenerator
  calc ‖y.val.val g‖
    _ = ‖⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ‖ := by
      rw [hg.inner_toL2_dsGenerator_rightRegularL2]
    _ ≤ ‖hg.toL2 l.dsGenerator‖ * ‖rightRegularL2 g (hg.toL2 y)‖ := norm_inner_le_norm _ _
    _ = ‖hg.toL2 y‖ := by simp [h_norm, rightRegularL2]

/-- The inner product that `U(𝔤) c_λ` inherits from `L²` is invariant under `𝔲(diag ε)`, and the
Casimir operator Ω = ∑ E_ab E_ba of `gl n` is at least `l.casimirValue`, the scalar by which Ω acts
on `c_λ`, on `U(𝔤) c_λ`. -/
theorem isUnitaryCasimirGe (hg : l.HasLargeGap A) : IsUnitaryCasimirGe l l.dsAction := by
  refine ⟨hg.isDerivedAction_toL2.form_E_eq_sign_mul isUnitaryRep_rightRegularL2, ?_⟩
  -- the Casimir operator is central, so it acts on the whole module by its eigenvalue on `c_λ`
  simp [dsAction, casimirK_generatedModule casimir_dsCoeffSmooth, sq]

end HCParam.HasLargeGap

end New

end SchurOrthogonality

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.KernelFixes
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ

The file studies the function `e_λ = New.HCParam.dsKernel l = deg_λ · conj c_λ` on `U(diag ε)`,
where `l = 2λ`, and the operator `π(f) = New.integratedRep π f = ∫ f(g) π(g) dg`. In the main
results `λ` has gap `500 n³ + A` (`New.HCParam.HasLargeGap`), `π` has growth `‖g‖ ^ A` and an
invariant positive definite sesquilinear form `B` on `X` (`New.IsUnitaryRep`), and the `gl n`-module
`ρ` on a complex space `M` is its derivative along a linear map `ι : M → X` (`New.IsDerivedAction`).

* `New.coeff_eq_dsCoeff_of_isKHighest` (rigidity): a `K`-highest vector `x` of weight
  `Λ = New.HCParam.lowestKType l` with Casimir value at least
  `κ_λ = New.HCParam.casimirValue l = |λ|² − |ρ|²` (ρ here the half-sum of positive roots) has the
  matrix coefficient `B x (π g x) = B x x c_λ(g)`.
* `New.integratedRep_fix_of_isKHighest`: if `‖g‖ ^ A f` is integrable and `f * e_λ = e_λ`, then
  `π(f)` fixes such a vector.
* `New.exists_integration_by_parts`, `New.integratedRep_dsKernel_casimir`: integration by parts, and
  `π(e_λ) Ω = κ_λ π(e_λ)`.
* `New.re_integratedRep_dsKernel_pos`, `New.integratedRep_eq_zero_of_notMem_rootCone`: a condition
  under which `π(e_λ)` does not kill a vector, and one under which it does.
* `New.HCParam.HasLargeGap.isIdempotentKernel_dsKernel`,
  `New.HCParam.HasLargeGap.exists_bump_conv_dsKernel`: `e_λ` is a minimal idempotent, reproduced by
  a bump function.

`ρ.casimirK 1` is the Casimir operator `Ω = ∑ E_ab E_ba` of all of `gl n` (all signs equal).

Notions from other files:
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.
* `New.HCParam.dsCoeff`, `New.HCParam.DsModule`: The function c_λ, and the module U(𝔤)c_λ it
  generates under right derivatives (action `New.HCParam.dsAction`, generator
  `New.HCParam.dsGenerator`).
* `New.weightMinors`, `New.HCParam.kTypeNormSq`: The coefficient m_ν of a highest vector of weight ν
  (a product of principal minors), and ∫_K |m_ν|².
* `New.HCParam.rootCone`: The cone of the positive roots for the order given by l.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.Theta.LocalCorrespondence` and `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for
sources.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New.GlModule _root_.Submodule _root_.WithLp _root_.GRHReadable.New.HCParam

-- `n` indexes the signs `ε`, `π` is a representation of `U(diag ε)` on `X`, and `f` is a function
-- on `U(diag ε)`
variable {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {A : ℕ} {X : Type*} {l : HCParam (n := n) ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

/-! ### The operator `π(f)` -/

variable {π f} [Nonempty n]
  {M Y W : Type*} [AddCommGroup M] [Module ℂ M]
  {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : M →ₗ[ℂ] X} {v : M} {c : ℝ} {ρ : GlModule n M}
  (hu : IsUnitaryRep A π B) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)

attribute [local fun_prop] IsUnitaryRep.continuous

omit [Nonempty n] in
/-- Let l be a parameter of any gap, π a representation as in `New.IsUnitaryRep` with derivative ρ
along ι, and v in M a K-highest vector of weight ν, with ν K-dominant for the order −l (ν b ≤ ν a
whenever ε a = ε b and l b < l a). Then for every continuous linear functional φ on X, ∫_K
conj(m_ν(k)) φ(π(k)ιv) dk = (∫_K |m_ν|²) φ(ιv), with m_ν = `weightMinors ν` and ∫_K
|m_ν|² = `ν.kTypeNormSq`. -/
theorem HCParam.IsKHighest.integral_conj_weightMinors_mul (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) {h : ℕ} {ν : HCParam ε}
    (hv_highest : l.IsKHighest ρ ν v) [h_gap : l.HasGap h] (hν : IsKDominant ε (-l) ν)
    (φ : X →L[ℂ] ℂ) :
    ∫ k : maxCompactU ε, conj (weightMinors ν k) * φ (π k (ι v)) ∂haarK ε =
      ν.kTypeNormSq * φ (ι v) := by
  -- The coefficient `k ↦ φ (π k (ι v))` is holomorphic of weight `ν` on `K`, so its integral
  -- against `conj (weightMinors ν k)` is `ν.kTypeNormSq` times its value at `1`. The lemmas are
  -- stated for a family of places; here the family is `Unit`.
  have h_cont (y : M) : Continuous fun g : USign ε ↦ φ (π g (ι y)) := by fun_prop
  have h_hol : IsHolOfWeight ε (-l) (fun _ : Unit ↦ ν)
      (fun k : Unit → USign ε ↦ φ (π (k ()) (ι v))) ε := by
    simpa using isHolOfWeight_coeffMap h_gap.neg.1 (fun _ : Unit ↦ by simpa using hv_highest)
      (fun _ ↦ hd.isCoeffMap φ) (.mkPiAlgebra ℂ Unit ℂ) fun _ ↦ h_cont
  simpa [mul_comm] using
    h_hol.integral_mul_conj_weightMinors h_gap.neg.1 hν ((h_cont v).comp (continuous_apply ()))

variable [CompleteSpace X]

/-! ### The kernel `e_λ`, its bump function, and the operator `π(e_λ)` -/

/-- Integration by parts. Let `λ = l / 2` have gap `500 n³ + A`, and let `π` be as in
`New.IsUnitaryRep` with derivative `ρ` along `ι`. Let `(-l).DsModule` be the space U(𝔤)c_{−λ}
generated by c_{−λ} under right derivatives, with gl_n-action `dsAction`. Then there is a linear map
`P` from this space to bounded operators on `X` such that (a) `P(c_{−λ})` is `π(e_λ)`, the
integrated operator `x ↦ ∫ e_λ(g) π(g) x dg` of `e_λ = l.dsKernel` = deg_λ · conj(c_λ); (b)
`P f (ι (ρ Y v)) = −P (Y·f) (ι v)` for all `Y` in gl_n(ℂ), `f` and `v`. -/
theorem exists_integration_by_parts (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) :
    ∃ P : (-l).DsModule →ₗ[ℂ] X →L[ℂ] X,
      -- (a) the operator of the kernel is the value of `P` at the generator
      integratedRep π l.dsKernel = P (-l).dsGenerator ∧
      -- (b) integration by parts
      ∀ (Y : Matrix n n ℂ) (f : (-l).DsModule) (v : M),
        P f (ι (ρ Y v)) = -P ((-l).dsAction Y f) (ι v) := by
  -- Take `l.formalDegree` times `P f = integratedRep π f`. For `Y` in the real Lie algebra put
  -- `F g = f g • π g (ι v)` and let `F'` be its derivative along `Y`. Then `∫ F' = 0`, because
  -- `∫ t in 0..1, F' (g * expU (t • Y)) = F (g * expU Y) - F g` and the measure is right invariant.
  have h_int (f : (-l).DsModule) (x : X) : Integrable fun g : USign ε ↦ f.val.val g • π g x :=
    integrable_smul_rep hu (HasLargeGap.integrable_mul_norm_pow hg.neg f A A.le_succ) x
  -- `P f = π(f)`, linear in `f` since all these integrands are integrable
  let P : (-l).DsModule →ₗ[ℂ] X →L[ℂ] X :=
    { toFun f := integratedRep π f.val.val
      map_add' := by
        simp [DFunLike.ext_iff, integratedRep, h_int, add_smul, strongIntegral_apply, integral_add]
      map_smul' := by simp [DFunLike.ext_iff, integratedRep, h_int, mul_smul, Integrable.fun_smul,
        strongIntegral_apply, integral_smul] }
  have h_real (Y : unitaryLie (signMatrix ε)) (f : (-l).DsModule) (v : M) :
      ∫ g : USign ε, f.val.val g • π g (ι (ρ Y v)) =
        -∫ g : USign ε, ((-l).dsAction Y f).val.val g • π g (ι v) := by
    let F (g : USign ε) : X := f.val.val g • π g (ι v)
    let F' (g : USign ε) : X :=
      f.val.val g • π g (ι (ρ Y v)) + ((-l).dsAction Y f).val.val g • π g (ι v)
    have hF : Integrable F := h_int f (ι v)
    have hF' : Integrable F' := (h_int f _).add (h_int _ _)
    have h_deriv (g : USign ε) (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ F (g * expU (s • Y))) (F' (g * expU (t • Y))) t :=
      (hasDerivAt_rightDeriv_expU f.val g Y t).smul (hd.isCoeffMap 1 g Y v t)
    have h_cont (g : USign ε) : Continuous fun t : ℝ ↦ F' (g * expU (t • Y)) := by fun_prop
    have h_ftc (g : USign ε) :
        ∫ t in Set.Ioc (0 : ℝ) 1, F' (g * expU (t • Y)) = F (g * expU Y) - F g := by
      simpa [intervalIntegral.integral_of_le] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ h_deriv g t) ((h_cont g).intervalIntegrable 0 1)
    rw [← add_eq_zero_iff_eq_neg, ← integral_add (h_int f _) (h_int _ _)]
    calc ∫ g : USign ε, F' g = ∫ t in Set.Ioc (0 : ℝ) 1, ∫ g : USign ε, F' g := by simp
      _ = ∫ g : USign ε, ∫ t in Set.Ioc (0 : ℝ) 1, F' (g * expU (t • Y)) :=
        (integral_skew_product (fun t ↦ map_mul_right_eq_self volume (expU (t • Y)))
          (hF'.comp_snd _)).2.symm
      _ = ∫ g : USign ε, (F (g * expU Y) - F g) := by simp only [h_ftc]
      _ = 0 := by simp [integral_sub (hF.comp_mul_right _) hF, integral_mul_right_eq_self F]
  refine ⟨l.formalDegree • P, ?_, fun Y f v ↦ ?_⟩
  · -- the generator `(-l).dsGenerator` is the conjugate of `l.dsCoeff`
    have h_kernel :
        l.dsKernel = (l.formalDegree • (-l).dsGenerator : (-l).DsModule).val.val :=
      funext fun g ↦ by simp [dsKernel]
    rw [h_kernel]
    exact P.map_smul l.formalDegree (-l).dsGenerator
  · -- a complex matrix is `Y₁ + I • Y₂` with `Y₁`, `Y₂` in the real Lie algebra
    rw [eq_unitaryLiePart_add_I_smul ε Y]
    -- expand both sides by linearity and use `h_real` on `Y₁` and `Y₂`
    simp [↓map_add, P, integratedRep, h_int, h_real, strongIntegral_apply]
    abel

/-- Let `l = 2λ` have gap `500 n³ + A`, let `e_λ = l.dsKernel`, and let `π` be a representation of
`U(diag ε)` on `X` with `IsUnitaryRep A π B` (strongly continuous, `‖π g‖ ≤ C‖g‖^A`, `B` hermitian,
positive definite and invariant) whose derivative along `ι` is the `gl n`-module `ρ`. Then
`π(e_λ) ι(Ω v) = κ_λ π(e_λ) ι(v)` for every `v`. Here `π(e_λ) = integratedRep π l.dsKernel`,
`Ω = ρ.casimirK 1` is the Casimir operator of `gl n`, and `κ_λ = New.HCParam.casimirValue l`. -/
theorem integratedRep_dsKernel_casimir (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) :
    integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
      ofReal l.casimirValue • integratedRep π l.dsKernel (ι v) := by
  obtain ⟨P, hP_eq, hP_ibp⟩ := exists_integration_by_parts hg hu hd
  -- the lemma on the Casimir value of `c_{-λ}` takes the gap of `-l` as an instance
  have gap_neg : (-l).HasLargeGap A := hg.neg
  have h_generator : (-l).dsAction.casimirK 1 (-l).dsGenerator =
      ofReal (-l).casimirValue • (-l).dsGenerator :=
    casimirK_generatedModule casimir_dsCoeffSmooth _
  -- integrate by parts twice (the signs cancel and `E a b`, `E b a` change places), then use the
  -- Casimir value at the generator
  calc
    integratedRep π l.dsKernel (ι (ρ.casimirK 1 v))
      = P ((-l).dsAction.casimirK 1 (-l).dsGenerator) (ι v) := by
        simpa [hP_eq, hP_ibp, casimir] using Finset.sum_comm
    _ = ofReal l.casimirValue • integratedRep π l.dsKernel (ι v) := by
        simp [hP_eq, h_generator, casimirValue, twoRho_neg]

/-- Let `λ = l / 2` have gap `500 n³ + A`, let `π` be as in `New.IsUnitaryRep` with derivative `ρ`
along `ι`, and let `v` be `K`-highest of weight `ν`. Suppose `ν - New.HCParam.lowestKType l` lies
outside `New.HCParam.rootCone l`, the cone of integer vectors `β` with `o ⬝ᵥ β ≤ 0` for every
integer `o` strictly reversing the order of `l`; this cone contains all sums of the roots
`e_a − e_b` with `l b < l a`. Then `π(e_λ)` kills every translate `π y (ι v)`, where
`e_λ = New.HCParam.dsKernel l` is `g ↦ deg_λ · conj(c_λ(g))` and `π(e_λ) x = ∫ e_λ(g) π(g) x dg`. -/
theorem integratedRep_eq_zero_of_notMem_rootCone (hg : l.HasLargeGap A)
    (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) {ν : n → ℤ}
    (hv : l.IsKHighest ρ ν v) (hν_cone : ν - l.lowestKType ∉ l.rootCone) (y : USign ε) :
    integratedRep π l.dsKernel (π y (ι v)) = 0 := by
  -- Averaging over `K` against `conj (weightMinors ν k)` multiplies `ι v` by `kTypeNormSq ν > 0`,
  -- but kills `dsCoeff` when `ν - l.lowestKType` is outside the cone. So the integral of `dsCoeff`
  -- against any coefficient of `π y (ι v)` vanishes, and the form of
  -- `integratedRep π l.dsKernel (π y (ι v))` with itself is one of these.
  by_contra h_ne
  -- `B` is an inner product for which `π` acts by isometries; so its coefficients are bounded.
  obtain ⟨H, _, _, j, h_inner, h_norm⟩ := hu.exists_innerProductSpace
  have hν : IsKDominant ε (-l) ν :=
    hv.isKDominant_of_isUnitaryRep hu hd fun h_zero ↦ h_ne (by simp [h_zero])
  let T : ℂ := (toHCParam ε ν).kTypeNormSq
  have h_vec (w : X) :
      ∫ k : maxCompactU ε, conj (weightMinors ν k) * B (π k.val⁻¹ w) (ι v) ∂haarK ε =
        T * B w (ι v) := by
    simpa [T, hu.form_apply_eq_form_inv_apply] using
      hv.integral_conj_weightMinors_mul hu hd hν (B w)
  have h_psi (g : USign ε) :
      ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff ↑(y * k * g) ∂haarK ε = 0 :=
    integral_conj_weightMinors_mul_dsCoeff_eq_zero hg y g hν hν_cone
  have h_zero (w : X) : ∫ g : USign ε, l.dsCoeff g * B (π y⁻¹ (π g w)) (ι v) = 0 := by
    -- Move the average over `K` from the coefficient to `dsCoeff`: `integral_conv` evaluates one
    -- double integral with the average on the coefficient (`on_vec`) or on `dsCoeff` (`on_psi`).
    have h_bdd : IsBoundedMeasurable fun g : USign ε ↦ B w (π g⁻¹ (ι v)) :=
      .of_continuous ⟨‖j w‖ * ‖j (ι v)‖, fun g ↦ by grw [← h_inner, norm_inner_le_norm, h_norm]⟩
    obtain ⟨on_vec, on_psi⟩ :=
      integral_conv (fun k : maxCompactU ε ↦ (y * k.val)⁻¹) (ν := haarK ε)
        (k := fun k : maxCompactU ε ↦ conj (weightMinors ν k))
        (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
        (hg.integrable l.dsGenerator) h_bdd
    have h_exchange :
        ∫ g : USign ε, l.dsCoeff g *
          (∫ k : maxCompactU ε, conj (weightMinors ν k) *
            B w (π ((y * k)⁻¹ * g)⁻¹ (ι v)) ∂haarK ε) =
        ∫ g : USign ε, (∫ k : maxCompactU ε, conj (weightMinors ν k) *
            l.dsCoeff ↑(y * k * g) ∂haarK ε) * B w (π g⁻¹ (ι v)) := by
      simpa using on_vec.symm.trans on_psi
    have h_average (g : USign ε) :
        ∫ k : maxCompactU ε, conj (weightMinors ν k) *
          B w (π ((y * k)⁻¹ * g)⁻¹ (ι v)) ∂haarK ε = T * B (π y⁻¹ (π g w)) (ι v) := by
      simpa [hu.form_apply_eq_form_inv_apply, rep_apply_apply, mul_assoc, -map_mul] using
        h_vec (π y⁻¹ (π g w))
    simp only [h_average, h_psi, zero_mul, integral_zero, mul_left_comm (l.dsCoeff _),
      integral_const_mul] at h_exchange
    exact (mul_eq_zero.1 h_exchange).resolve_left (by simp [T, ne_of_gt])
  let w : X := integratedRep π l.dsKernel (π y (ι v))
  have h_integrand (g : USign ε) : l.dsKernel g⁻¹ • B w (π g⁻¹ (π y (ι v))) =
      l.formalDegree * (l.dsCoeff g * B (π y⁻¹ (π g w)) (ι v)) := by
    simp [dsKernel, ↓dsCoeff_inv, hu.form_apply_eq_form_inv_apply, mul_assoc]
  have h_self : B w w = 0 := by
    rw [map_integratedRep hu (hg.integrable_dsKernel_mul_norm_pow A A.le_succ),
      ← integral_inv_eq_self]
    simp only [h_integrand, integral_const_mul, h_zero, mul_zero]
  simpa [h_self] using hu.pos w h_ne

/-! ### Rigidity of highest vectors -/

attribute [-simp] Complex.coe_smul coe_inner Subtype.forall in
omit [CompleteSpace X] in
/-- Rigidity. Let `λ` have gap `500 n³ + A`, let `π` be a representation of `U(diag ε)` with
invariant positive form `B` and growth exponent `A` (`New.IsUnitaryRep`), and `ρ` its derivative
along `ι`. Let `v` be `K`-highest of weight `New.HCParam.lowestKType l` with `ι (Ω v) = c • ι v` for
the Casimir operator `Ω` of `gl n`, where `c ≥ New.HCParam.casimirValue l`. Then
`B (ι v) (π g (ι v)) = B (ι v) (ι v) c_λ(g)` for all `g`, where `c_λ = New.HCParam.dsCoeff l`.

A variant of Parthasarathy's criterion recognizing a discrete series by its lowest `K`-type `μ`: for
a large gap, with a Casimir bound in place of the absence of the types `μ - α`, as an equality of
matrix coefficients. -/
theorem coeff_eq_dsCoeff_of_isKHighest (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hv : l.IsKHighest ρ l.lowestKType v)
    (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v) (hc_ge : l.casimirValue ≤ c) (g : USign ε) :
    B (ι v) (π g (ι v)) = B (ι v) (ι v) * l.dsCoeff g := by
  -- Let `x` be the image of `v` in an inner product space for `B` (`inner_j`), on which `π` acts
  -- by isometries (`norm_j`). In the sum of the module generated by `x` with `l.DsModule` the
  -- vector `(x, -⟪x, x⟫ • dsGenerator)` is highest and orthogonal to `(x, dsGenerator)`, hence to
  -- all that the latter generates. Test this on coefficients.
  obtain ⟨H, _, _, j, inner_j, norm_j⟩ := hu.exists_innerProductSpace
  let jι : M →ₗ[ℂ] H := j.toLinearMap ∘ₗ ι
  let x : jι.range := jι.rangeRestrict v
  obtain ⟨σ, σ_apply, gen_unitary⟩ : ∃ σ : GlModule n jι.range,
      (∀ (Y : Matrix n n ℂ) (w : M), σ Y (jι.rangeRestrict w) = jι.rangeRestrict (ρ Y w)) ∧
      IsUnitaryCasimirGe l (σ.generatedModule x) :=
    exists_isUnitaryCasimirGe_generatedModule hu hd j inner_j hv_casimir hc_ge
  have gen_apply (Y : Matrix n n ℂ) (u : M) (hu_mem : jι.rangeRestrict u ∈ σ.filtration 1 x 0) :
      (σ.generatedModule x Y ⟨jι.rangeRestrict u, hu_mem⟩ : H) = j (ι (ρ Y u)) :=
    congrArg Subtype.val (σ_apply Y u)
  -- the componentwise action `P` on the orthogonal sum of the two modules
  obtain ⟨P, P_apply, P_unitary⟩ := gen_unitary.exists_prodL2 hg.isUnitaryCasimirGe
  let d (t : ℂ) : WithLp 2 (σ.filtration 1 x 0 × l.DsModule) :=
    toLp 2 (⟨x, self_mem_filtration⟩, t • l.dsGenerator)
  have highest (t : ℂ) : l.IsKHighest P l.lowestKType (d t) := by
    have gen_highest := isKHighest_dsGenerator hg
    have gen_mk (Y : Matrix n n ℂ) (y : σ.filtration 1 x 0) :
        σ.generatedModule x Y y = ⟨σ Y y.val, (σ.generatedModule x Y y).prop⟩ := rfl
    simp_all [d, x, jι, smul_smul, mul_comm, IsKHighest, WithLp.ext_iff]
  -- A highest vector is orthogonal to lowered vectors, and `norm_dsGenerator` handles `d 1` itself.
  have perp_zero : d (-inner ℂ x x) ∈ (P.filtration ε (d 1) 0)ᗮ :=
    (highest 1).filtration_le_of_word_mem (innerSLFlip ℂ _).ker
      (by simp +contextual [P_unitary.inner_E_left, (highest _).2, -neg_smul,
        Module.End.mem_invtSubmodule_iff_forall_mem_of_mem])
      (by simp [d, hg.norm_dsGenerator, word, ← norm_coe])
  -- Orthogonality to the step `0` of the filtration spreads to all steps.
  have perp (s : ℕ) : d (-inner ℂ x x) ∈ (P.filtration ε (d 1) s)ᗮ :=
    mem_orthogonal_filtration_of_casimirK 0 P_unitary (highest 1) _ (highest _).casimirK_eq_smul
      (by simp) perp_zero s
  -- the coefficient map `(j (ι u), w) ↦ B (ι v) (π g (ι u)) - ⟪x, x⟫ * w g` is bounded, and by
  -- `perp` it vanishes for `g = 1` on all that `d 1` generates; so it vanishes on `d 1` for every
  -- `g` (analytic vectors, `coeffMap_eq_zero`)
  let coef (g : USign ε) : WithLp 2 (σ.filtration 1 x 0 × l.DsModule) →ₗ[ℂ] ℂ :=
    { toFun w := B (ι v) (π g (j.symm w.fst)) - inner ℂ x x * w.snd.val.val g
      map_add' w w' := by simp [mul_add, add_sub_add_comm]
      map_smul' t w := by simp [mul_sub, mul_left_comm] }
  have coef_apply (g : USign ε) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule)) :
      coef g w = B (ι v) (π g (j.symm w.fst)) - inner ℂ x x * w.snd.val.val g := rfl
  have is_coef : P.IsCoeffMap coef := by
    rintro g Y ⟨⟨y, hy⟩, w⟩ t
    obtain ⟨u, rfl⟩ := jι.surjective_rangeRestrict y
    simp only [coef_apply, P_apply, WithLp.toLp_fst, WithLp.toLp_snd, gen_apply]
    refine .sub ?_ (.const_mul _ (hasDerivAt_rightDeriv_expU ..))
    simpa [jι] using hd.isCoeffMap (B (ι v)) g Y u t
  have bounded (g : USign ε) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule)) :
      ‖coef g w‖ ≤ (‖j (ι v)‖ + ‖inner ℂ x x‖) * ‖w‖ := by
    have h_fst : ‖B (ι v) (π g (j.symm w.fst))‖ ≤ ‖j (ι v)‖ * ‖w‖ := by
      grw [← inner_j, norm_inner_le_norm, norm_j, j.apply_symm_apply, norm_coe, norm_coe,
        WithLp.norm_fst_le]
    grw [coef_apply, norm_sub_le, norm_mul, h_fst, hg.norm_apply_le_norm, WithLp.norm_snd_le,
      add_mul]
  have at_one (s : ℕ) (w : WithLp 2 (σ.filtration 1 x 0 × l.DsModule))
      (hw : w ∈ P.filtration ε (d 1) s) : coef 1 w = 0 := by
    have h_inner : inner ℂ (d (-inner ℂ x x)) w = coef 1 w := by
      have inner_fst : inner ℂ ⟨x, self_mem_filtration⟩ w.fst = B (ι v) (j.symm w.fst) := by
        rw [← inner_j, j.apply_symm_apply, coe_inner, coe_inner]
        rfl
      have inner_snd : inner ℂ l.dsGenerator w.snd = w.snd.val.val 1 := by
        rw [← hg.isDerivedAction_toL2_and_inner_toL2.2.1, map_one]
        rfl
      simp [coef_apply, d, inner_fst, inner_snd, ↓inner_smul_left, sub_eq_add_neg]
    rw [← h_inner]
    exact inner_left_of_mem_orthogonal hw (perp s)
  have h_zero : coef g (d 1) = 0 :=
    (highest 1).coeffMap_eq_zero P_unitary is_coef bounded at_one g
  have x_norm_sq : inner ℂ x x = B (ι v) (ι v) := inner_j (ι v) (ι v)
  rw [coef_apply, x_norm_sq] at h_zero
  simpa [d, x, jι, sub_eq_zero] using h_zero

/-- Let `λ = l / 2` have gap `500 n³ + A`, let `π`, `B` be as in `New.IsUnitaryRep` with
exponent `A`, `ρ` the derivative of `π` along `ι`, and `‖g‖ ^ A • f g` integrable. Suppose (a)
`f * e_λ = e_λ` for `e_λ = New.HCParam.dsKernel l`; (b) `v` is `K`-highest of weight
`New.HCParam.lowestKType l`; (c) `ι (Ω v) = c • ι v` for the Casimir operator `Ω = ρ.casimirK 1`,
with `c ≥ New.HCParam.casimirValue l`. Then `π(f) = ∫ f(g) π(g) dg` fixes `ι v`. -/
theorem integratedRep_fix_of_isKHighest (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)
    (hv : l.IsKHighest ρ l.lowestKType v) (hv_casimir : ι (ρ.casimirK 1 v) = ofReal c • ι v)
    (hc_ge : l.casimirValue ≤ c)
    (h_repr : ∀ g : USign ε, ∫ y : USign ε, f y * l.dsKernel (y⁻¹ * g) = l.dsKernel g) :
    integratedRep π f (ι v) = ι v := by
  -- The vector `d = π(f) x - x`, with `x = ι v`, is orthogonal to the orbit of `x`, by `h_repr` and
  -- `B x (π g x) = B x x * l.dsCoeff g` (`coeff_eq_dsCoeff_of_isKHighest`); so it is orthogonal to
  -- itself.
  by_contra h_ne
  have h_psi (g : USign ε) : ∫ y : USign ε, f y * l.dsCoeff ↑(g * y) = l.dsCoeff g := by
    simpa [↓← dsCoeff_inv, mul_left_comm (f _), dsKernel, integral_const_mul, ne_of_gt] using
      h_repr g⁻¹
  let d : X := integratedRep π f (ι v) - ι v
  have h_orth (g : USign ε) : B d (π g (ι v)) = 0 := by
    rw [← hu.conj_symm, map_sub, map_integratedRep hu hf, ← inv_inv g]
    simp only [← hu.form_apply_eq_form_inv_apply, rep_apply_apply,
      coeff_eq_dsCoeff_of_isKHighest hg hu hd hv hv_casimir hc_ge, smul_eq_mul, mul_left_comm (f _),
      integral_const_mul, h_psi, sub_self, map_zero]
  have h_zero : B d d = 0 := calc
    _ = B d (integratedRep π f (ι v)) - B d (π 1 (ι v)) := by rw [map_one, ← map_sub]; rfl
    _ = 0 := by simp only [map_integratedRep hu hf, h_orth, smul_zero, integral_zero, sub_zero]
  simpa [h_zero] using hu.pos d (sub_ne_zero.2 h_ne)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

section RealConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.CompactlySupported _root_.Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

/-- For `n` nonempty and `g` in G_∞, the product over the infinite places of the operator norms
‖g_w‖ is at least 1 and at least each of its factors. -/
theorem le_prod_opNorm [Nonempty n] (g : GInf E s) :
    1 ≤ ∏ w : NumberField.InfinitePlace E, ‖(g w).val.val‖ ∧
    ∀ w : NumberField.InfinitePlace E,
      ‖(g w).val.val‖ ≤ ∏ v : NumberField.InfinitePlace E, ‖(g v).val.val‖ := by
  have h_one (v : NumberField.InfinitePlace E) : 1 ≤ ‖(g v).val.val‖ := U.one_le_norm (g v)
  refine ⟨one_le_prod₀ fun v _ ↦ h_one v, fun w ↦ ?_⟩
  rw [← mul_prod_erase univ _ (mem_univ w)]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_prod₀ fun v _ ↦ h_one v)

/-- The oscillation of an average is bounded by that of the kernel in L¹. Let α be integrable on
G_∞, F bounded and measurable on G, u a real point, real points sitting in G as x ↦ (x, 1), and
R(α)F(g) = ∫_{G_∞} α(x)F(gx) dx (`realConv`). If C ≥ 0 and |F(gx)| ≤ C for all real x with
α(u⁻¹x) ≠ α(x), then |R(α)F(gu) − R(α)F(g)| ≤ ‖α(u⁻¹ ·) − α‖₁ C. -/
lemma norm_realConv_mul_sub_le (hF : IsBoundedMeasurable F) (hα : Integrable α) (g : G E s)
    (u : GInf E s) {C : ℝ} (_hC_nonneg : 0 ≤ C)
    (hC : ∀ x : GInf E s, α (u⁻¹ * x) ≠ α x → ‖F (g * (x, 1))‖ ≤ C) :
    ‖realConv α F (g * (u, 1)) - realConv α F g‖ ≤
      (∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) * C := by
  -- The difference of the averages is ∫ (α(u⁻¹x) - α(x)) F(gx) dx.
  have h_int {β : GInf E s → ℂ} (hβ : Integrable β) :
      Integrable fun x : GInf E s ↦ β x * F (g * (x, 1)) :=
    hF.integrable_mul_comp hβ (fun x : GInf E s ↦ g * (x, 1)) (by fun_prop)
  have h_shift : realConv α F (g * (u, 1)) = ∫ x, α (u⁻¹ * x) * F (g * (x, 1)) := by
    rw [← integral_mul_left_eq_self (fun x : GInf E s ↦ α (u⁻¹ * x) * F (g * (x, 1))) u]
    simp [realConv, mul_assoc]
  have h_eq : realConv α F (g * (u, 1)) - realConv α F g =
      ∫ x, (α (u⁻¹ * x) - α x) * F (g * (x, 1)) := by
    rw [h_shift, realConv, ← integral_sub (h_int (hα.comp_mul_left u⁻¹)) (h_int hα)]
    simp only [sub_mul]
  -- Where the first factor does not vanish, the second has norm at most `C`.
  have h_le (x : GInf E s) :
      ‖(α (u⁻¹ * x) - α x) * F (g * (x, 1))‖ ≤ ‖α (u⁻¹ * x) - α x‖ * C := by
    by_cases hx : α (u⁻¹ * x) = α x
    · simp [hx]
    · exact norm_mul_le_of_le le_rfl (hC x hx)
  rw [h_eq, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (((hα.comp_mul_left u⁻¹).sub hα).norm.mul_const C)
    (.of_forall h_le)

/-- Averaging twice is averaging against a convolution: for F measurable and bounded, α and p
integrable and a in G_∞, applying R(p), then right translation by a, then R(α) is R of the function
y ↦ ∫ α(x) p((xa)⁻¹y) dx. Here R = `realConv` is right convolution over G_∞. -/
theorem realConv_realConv (hF : IsBoundedMeasurable F) (hα : Integrable α) {p : GInf E s → ℂ}
    (hp : Integrable p) (a : GInf E s) :
    realConv α (fun g : G E s ↦ realConv p F (g * (a, 1))) =
      realConv (fun y : GInf E s ↦ ∫ x : GInf E s, α x * p ((x * a)⁻¹ * y)) F := by
  ext ⟨g, k⟩
  -- Fubini's theorem and a left translation of the inner variable by `x * a`.
  have h_meas : Measurable fun x : GInf E s ↦ ((g * x, k) : G E s) := by fun_prop
  have h_conv : ∫ x, α x * ∫ y, p y * F (g * (x * a * y), k) =
      ∫ y, (∫ x, α x * p ((x * a)⁻¹ * y)) * F (g * y, k) :=
    integral_smul_integral_eq_integral_conv_smul (fun x : GInf E s ↦ x * a) hα hp
      (hF.comp h_meas) (by fun_prop)
  simpa [realConv, mul_assoc, Prod.mul_def] using h_conv

/-- For a cusp kernel e (an integrable idempotent kernel on G_∞ with decay, `IsCuspKernel`) there is
a continuous compactly supported α on G_∞ with α ∗ e = e, and so R(α)R(e)F = R(e)F for every bounded
measurable F on G. Here R(α)F(g) = ∫_{G_∞} α(x) F(gx) dx is `realConv`. -/
theorem IsCuspKernel.exists_realConv_realConv_eq {B : ℕ} {e : GInf E s → ℂ}
    (he : IsCuspKernel B e) :
    ∃ α : GInf E s →C_c ℂ,
      (∀ y : GInf E s, ∫ x : GInf E s, α x * e (x⁻¹ * y) = e y) ∧
      ∀ F : G E s → ℂ, IsBoundedMeasurable F → realConv α (realConv e F) = realConv e F := by
  obtain ⟨α, hα⟩ := he.exists_bump
  refine ⟨α, hα, fun F hF ↦ ?_⟩
  simpa [hα, Prod.mk_one_one] using realConv_realConv hF α.integrable he.integrable 1

end New

end RealConvolution

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.UnipotentRadical
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The mean along a unipotent radical vanishes; reduction in the radical

This file defines the adelic unipotent radical `New.unipotentRadical` of the stabiliser of the
span of the columns of an isotropic adelic matrix. A bounded continuous function that is fixed by
right convolution with a cusp kernel `e` (`New.IsCuspKernel`) and invariant under the rational
points of the radical, of finite covolume, has mean zero along the radical. From this it derives a
bound by the oscillation for such functions. It also gives the matrix algebra for the reduction
step, `New.Reduction.radicalElem` and `New.Reduction.IsIntBounded`, which moves an adelic point of a
unipotent radical close to `1` by a rational element.

## Main definitions and results

* `New.Space.integral_unipotentRadical_eq_zero`: the mean along the radical vanishes.
* `New.unipotentRadical`: the points `g` of the adelic unitary group that fix the span `A` of the
  columns of `a` pointwise and satisfy `uᴴ J (g v) = uᴴ J v` for all `u`, `v` in `A^⊥`, where
  `J = stdForm E s`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places (in the coordinates x⁻¹ X this
  form is the adelic matrix `stdForm E s`); `V.Γ` is its group of rational points in the adelic
  group G = G_∞ × G_f, and `V.move g` has the point xg.
* `New.realConv`: R(k)F(g) = ∫ k(x) F(gx) dx over G_∞ (`New.GInf`, one copy of U(diag s) for each
  infinite place of E), for k on G_∞ and F on G.
* `New.IsCuspKernel`: a minimal idempotent for convolution on G_∞ that decays polynomially and is
  reproduced by a compactly supported function.
* `New.dilationGroup a`: the pairs (g, c) such that g is the scalar c on the columns of a and
  wᴴ J (g v) = wᴴ J v for all v, w orthogonal to these columns.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.Cuspidality` for sources.
-/

/-! ## The mean along a unipotent radical vanishes -/

section Cuspidal

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.Metric _root_.NumberField

namespace New

/-- An element `x` of the unitary group of `J` is a dilation along `A` by the factor `1` if and only
if it fixes `A` and `wᴴ J x v = wᴴ J v` for all `v`, `w` orthogonal to `A`. -/
theorem mk_one_mem_dilationGroup_iff {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {J : Matrix n n R} {A : Matrix n m R} {x : U J} :
    (x, 1) ∈ dilationGroup A ↔ (x : Matrix n n R) * A = A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (x * v)) = wᴴ * (J * v) := by
  change (x : Matrix n n R) * A = (1 : Rˣ) • A ∧ _ ↔ _
  exact and_congr_left' (by rw [one_smul])

/-- The points `g` of the adelic unitary group that fix the span `A` of the columns of `a` pointwise
and satisfy `uᴴ J (g v) = uᴴ J v` for all `u`, `v` in `A^⊥`, where `J = stdForm E s`. For isotropic
`A` with `A^⊥⊥ = A` these are the points that fix `A` and `A^⊥ / A` pointwise: the unipotent radical
of the stabiliser of `A`. -/
noncomputable def unipotentRadical {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (s : n → ℤˣ) (a : Matrix n n (𝔸 E)) : Subgroup (G E s) :=
  (dilationGroup (m := n) a).comap (G.toUnitary.toMonoidHom.prod 1)

end New

end Cuspidal

/-!
## Unipotent radical elements and bounded adelic matrices

Algebra for the reduction step, which moves an adelic point of a unipotent radical close to `1` by a
rational element. The algebra is done for square matrices over a commutative ring `R` with
involution and a hermitian unit `J`.

* `New.Reduction.IsIntBounded`: adelic matrices that are integral at the finite places and of
  operator norm at most `r` at the infinite ones, with the behaviour of the bound under `star`,
  multiples, products and differences.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.KernelBound
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The sum of a majorant over the rational points

For a test function `φ` on the finite points, the sum of `|φ(y_fin)| ‖y_∞‖ ^ (-8 n² - 1)` over all
`y = g⁻¹ γ x`, `γ` rational, is bounded by a constant times `Ht(x) ^ (4 f n²)`, uniformly in `g`.
Here `‖y_∞‖` is the product of the operator norms at the infinite places, `Ht(x)` is `V.height x`,
`f` is the number of infinite places, and in such exponents `n` stands for the dimension `card n`.
The translates `g⁻¹ γ x B` of a small box `B` are disjoint, the majorant at the base point of each
is at most a bounded multiple of its values there, and it is integrable.

* `New.tsum_mul_measure_le_lintegral`: a sum over disjoint translates against an integral.
* `New.Space.exists_levelBox_disjoint`: the translates of the box `New.levelBox` are disjoint.
* `New.Space.exists_tsum_majorant_le`: the bound for the sum of `New.Space.majorant`.

Notions from other files:
* `G E s = GInf E s × Gf E n` is the adelic unitary group: one copy of the real unitary group
  `USign s` of the signs `s` at each infinite place, times the finite adelic group `Gf E n`.
* `stdLevel E n` is the subgroup of integral points of `Gf E n`; a level is an open subgroup of it.
* For `V : Space E n s`, a hermitian space on `Eⁿ` with a base lattice `V.baseLattice`, `U V.J` is
  the group of rational points and `V.ratEmbed` its embedding into `G E s`.
* `V.height x` is the inverse of the first minimum, cut off at `1`, of the lattice of `V` at `x`,
  that is, of the base lattice of the translate `V.move x`.
* `TestFunction (Gf E n)` is the Schwartz–Bruhat space of `Gf E n` (locally constant functions of
  compact support).

## Relation to the literature

Known result: Sum over the rational points of a majorant of a test function, bounded by a power of
the height. This is the standard estimate for the kernel of a trace formula.
-/

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.ENNReal

noncomputable section

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ}

namespace Space

variable (V : Space E n s)

instance instCountableGeneralLinearGroup : Countable (GL n E) := Units.val_injective.countable

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.LocalCorrespondence
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of joint harmonics, Howe's argument and the local theta correspondence

This file works in the polynomial (Fock) model of a dual pair of unitary groups. For matching
parameters, a joint harmonic is built as a product of minors along layers. For an oscillator pair,
the projection of a joint harmonic by the discrete series kernel is then nonzero, is fixed by
`π'(f)` for functions `f` that reproduce the kernel of the second group, and generates all projected
polynomial vectors under bump functions of the second group.

## Main definitions and results

* `New.IsLayering`: finitely many layers, each a list of rows paired with columns, of weight `ν`.
* `New.IsMatch.isLayering`: for matching parameters (`New.IsMatch`) the sets of variables
  `New.FockDualPair.Layer` are layers of weight `New.HCParam.lowestKType l`.
* `New.IsMatch.exists_isJointHarmonic`: hence a joint harmonic (`New.IsJointHarmonic`) exists.
* `New.IsJointHarmonic.howe_argument`: in the polynomial (Fock) model with its row action
  `T.oscRows` and column action `T.swap.oscRows`, a subspace that is stable under the columns,
  contains a joint harmonic (`New.IsJointHarmonic`) and contains certain images of the row operators
  is the whole space.
* `New.OscillatorPair.re_inner_integratedRep_pos`: for a joint harmonic `Φ` and `Φ₁ = π(e_λ) Φ`,
  with `e_λ` the discrete series kernel, `⟨Φ, Φ₁⟩` has positive real part.
* `New.OscillatorPair.integratedRep_integratedRep_eq_self`: `π'(f) Φ₁ = Φ₁` for every `f` of
  suitable decay that reproduces `e_λ'`; the proof compares the Casimir operators of the two groups
  on `Φ` and uses `New.integratedRep_fix_of_isKHighest`.
* `New.OscillatorPair.exists_bump_integratedRep_eq`: every `π(e_λ) P` is obtained from `Φ₁` by a
  bump function of the second group; the proof rests on `New.IsJointHarmonic.howe_argument`.

Notions from other files:
* `New.HCParam.IsKHighest`: each matrix unit `E a a` acts on `x` by `ν a`, and `x` is killed by the
  compact raising operators, the `E a b` with `ε a = ε b` and `l b < l a`.
* `New.IsJointHarmonic`: `l` and `l'` match (`New.IsMatch`), and `Φ ≠ 0` is highest for rows and
  columns, of the weights of the two lowest `K`-types, and harmonic along rows and columns.
* `New.OscillatorPair`: two commuting oscillator representations on one Fock space, one acting on
  the rows and one on the columns.
* `New.pairSign`: the sign `σ * ε r * ε' c` of the variable in row `r` and column `c`, with
  `σ = T.globalSign`; `T.varSign (r, c)` is this sign.
* `New.FockDualPair.IsMatchedPair`: the row `r` is matched with the column `c`: with `n = card R`,
  `n' = card C`, `γ = T.rowShift`, `γ' = T.columnShift` and `a = l r - 2γ + n'`, one
  has `a = -(l' c - 2γ' + n)` and `|n - n'| < σ * ε r * ε' c * a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.

## Relation to the literature

Known result: Theta correspondence of discrete series for real unitary dual pairs, with joint
harmonics. Only matched parameters with large gaps on Fock space are treated. The joint harmonic
exists and is unique up to scalar, and its projection is fixed by the partner's `π'(f)` for every
`f` of suitable decay that reproduces the partner's discrete series kernel. The projection of every
polynomial vector is a compactly supported smoothing, under the second group, of the projected joint
harmonic. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, First occurrence for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999)
636-657, Theorem 2.7.
-/

/-!
## Products of minors along layers and existence of joint harmonics

Existence of joint harmonics in the Fock model `T` of a dual pair of unitary groups. Polynomials in
the variables `X (T.varEquiv (r, c))` carry two actions. `New.FockDualPair.oscRows` is an action of
`gl R` (rows `r`, signs `ε`). `New.FockDualPair.vacuumWeight` is the weight of the vacuum `1`.
`New.FockDualPair.IsTermwiseHarmonic` forbids, in a monomial, two variables in one column from rows
of opposite signs; for `T.swap` it is the same with rows and columns exchanged.

A matched pair (row `r`, column `c`) occurs in `|New.FockDualPair.relWeight l r|` layers, one at
each level below that number. The signs cut the variables into four quadrants; the layers of one
pair of signs are nested and give the leading minors of that quadrant.
-/

/-!
## Howe's argument in Fock space

The proof is an induction on the degree with the Fischer inner product, ending in the uniqueness of
the joint harmonic.
-/

/-!
## The projected joint harmonic and the local theta correspondence

The analytic part of the local theta correspondence. Let `π`, `π'` be an oscillator pair on Fock
space (`New.OscillatorPair`), `Φ` a joint harmonic of parameters `l`, `l'`
(`New.IsJointHarmonic`), and `Φ₁ = π(e_λ) Φ`, where `π(f) = ∫ f g • π g` is
`New.integratedRep π f`, `e_λ` is `New.HCParam.dsKernel l` (the signs come from the type of `l`),
and a polynomial is read as a vector of Fock space by `New.Fock.polyVector`.

The results are stated for the projection `π(e_λ)` of the first group, which acts on the rows; those
for the second group follow by `New.OscillatorPair.swap`. To work with `-λ` in place of `λ`, apply
them to the parameters `-l` and `-l'`; the kernel `e_{-λ}` is the conjugate of `e_λ`.
-/

namespace New.OscillatorPair

variable {R C I : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype I]
  [DecidableEq I] {η : I → ℤˣ} {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'}
  {Φ : MvPolynomial I ℂ} {T : FockDualPair (R := R) (C := C) ε ε' I}
  {π : USign ε →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}
  {π' : USign ε' →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}

open _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator

/-- The operator `π(e_λ)` commutes with the action of the second group. -/
theorem map_integratedRep_dsKernel (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) (g' : USign ε') (x : fockSpace η) :
    π' g' (integratedRep π l.dsKernel x) = integratedRep π l.dsKernel (π' g' x) := by
  -- `π(e_λ)` is an integral over the first group, and `π' g'` commutes with each `π g`.
  have h_int (L : fockSpace η →L[ℂ] fockSpace η) (y : fockSpace η) :
      L (integratedRep π l.dsKernel y) = ∫ g : USign ε, l.dsKernel g • L (π g y) :=
    map_integratedRep hp.unitary_rep
      ((hΦ.hasLargeGap le_rfl).integrable_dsKernel_mul_norm_pow _ (Nat.le_succ _)) L y
  calc π' g' (integratedRep π l.dsKernel x) = ∫ g : USign ε, l.dsKernel g • π g (π' g' x) := by
        simp only [h_int, ← mul_apply_eq_comp, (hp.commute _ g').eq]
    _ = integratedRep π l.dsKernel (π' g' x) := (h_int 1 _).symm

/-- Along the map `P ↦ π(e_λ) P` from polynomials to Fock space, the representation `π'` of the
second group has the column action `T.swap.oscRows` as its derived action. -/
theorem isDerivedAction_integratedRep (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) :
    IsDerivedAction π' ((integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η)
      T.swap.oscRows := by
  intro Y v
  -- `π(e_λ)` may be applied to the derivative of `π'` along `polyVector`.
  simpa [hp.map_integratedRep_dsKernel hΦ] using
    (hp.column_rep.derives Y v).map_clm (integratedRep π l.dsKernel)

/-- Let `Φ` be a joint harmonic (nonzero, highest of the lowest `K`-types and harmonic on both
sides) of an oscillator pair `π`, `π'` (commuting oscillator representations) and `f` a function on
the second group such that `g ↦ f g ‖g‖ ^ card I` is integrable and `f * e_λ' = e_λ'`, where `e_λ`
and `e_λ'` are the discrete series kernels of the parameters `l` and `l'`. Then the operator `π'(f)`
fixes `π(e_λ) Φ`. This applies to `f = e_λ'` and to bump functions that reproduce `e_λ'`. -/
theorem integratedRep_integratedRep_eq_self (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) {f : USign ε' → ℂ}
    (hf : Integrable fun g : USign ε' ↦ f g * ‖g.val.val‖ ^ Fintype.card I)
    (h_repro : ∀ g : USign ε', ∫ y : USign ε', f y * l'.dsKernel (y⁻¹ * g) = l'.dsKernel g) :
    integratedRep π' f (integratedRep π l.dsKernel Φ) = integratedRep π l.dsKernel Φ := by
  -- Put `proj P = π(e_λ) P`. The polynomial `Φ` is highest of weight `Λ'` for the second group, so
  -- by rigidity it suffices that `proj Φ` has the Casimir value `l'.casimirValue`. Compare the
  -- centred Casimir elements of the two groups.
  obtain ⟨-, highest', -, ⟨h_weight, -⟩, -⟩ := hΦ.isJointHighest
  let proj : MvPolynomial I ℂ →ₗ[ℂ] fockSpace η :=
    (integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η
  have h_casimir : proj (T.oscRows.casimirK 1 Φ) = (l.casimirValue : ℂ) • proj Φ :=
    integratedRep_dsKernel_casimir (hΦ.hasLargeGap le_rfl) hp.unitary_rep hp.derives
  have h_first : proj (T.oscRows.centredCasimir T.centre Φ) =
      (∑ r, (l r / 2 - T.centre) ^ 2 - card R * (card R ^ 2 - 1) / 12 : ℂ) • proj Φ := by
    rw [centredCasimir_apply _ _ h_weight, map_add, map_sub, map_smul, map_smul, h_casimir,
      ← hΦ.hasGap_row.casimirValue_sub_centre, add_smul, sub_smul]
  have h_second : proj (T.swap.oscRows.centredCasimir T.swap.centre Φ) =
      (∑ c, (l' c / 2 - T.swap.centre) ^ 2 - card C * (card C ^ 2 - 1) / 12 : ℂ) • proj Φ := by
    rw [T.centredCasimir_swap_oscRows_eq_add, LinearMap.add_apply, map_add, h_first,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, ← add_smul,
      hΦ.centred_casimirValue_eq]
  -- Restore the centre of the second group.
  have h_casimir' : proj (T.swap.oscRows.casimirK 1 Φ) = (l'.casimirValue : ℂ) • proj Φ := by
    rw [centredCasimir_apply _ _ highest'.1, map_add, map_sub, map_smul, map_smul,
      ← hΦ.hasGap_column.casimirValue_sub_centre, add_smul, sub_smul] at h_second
    exact sub_left_injective (add_right_cancel h_second)
  exact integratedRep_fix_of_isKHighest (ι := proj) (hΦ.swap.hasLargeGap le_rfl)
    hp.column_rep.unitary_rep (hp.isDerivedAction_integratedRep hΦ) hf highest' h_casimir' le_rfl
    h_repro

/-- If `Q` is highest of a weight `ν` with `ν - Λ` outside the cone of the positive roots, where `Λ`
is the lowest `K`-type of `l`, then `π(e_λ)` kills every derivative `Y Q` of `Q` along the rows. -/
theorem integratedRep_oscRows_eq_zero (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) {ν : R → ℤ} {Q : MvPolynomial I ℂ}
    (hQ : l.IsKHighest T.oscRows ν Q) (hν : ν - l.lowestKType ∉ l.rootCone) (Y : Matrix R R ℂ) :
    integratedRep π l.dsKernel (polyVector η (T.oscRows Y Q)) = 0 := by
  -- `π(e_λ)` kills the orbit of `Q`, hence also its derivatives.
  have h_unitary (Z : unitaryLie (signMatrix ε)) :
      integratedRep π l.dsKernel (polyVector η (T.oscRows Z Q)) = 0 := by
    have h_deriv : HasDerivAt
        (fun t : ℝ ↦ integratedRep π l.dsKernel (π (expU (t • Z)) (polyVector η Q))) _ 0 :=
      (hp.derives Z Q).map_clm (integratedRep π l.dsKernel)
    simp [← h_deriv.deriv, integratedRep_eq_zero_of_notMem_rootCone (hΦ.hasLargeGap le_rfl)
      hp.unitary_rep hp.derives hQ hν]
  rw [eq_unitaryLiePart_add_I_smul ε Y]
  simp [h_unitary]

/-- Let `π`, `π'` be an oscillator pair for `T`: commuting representations of `U(ε)` and `U(ε')` on
one Fock space, acting on the rows and columns. Let `R`, `C` be nonempty. Let `Φ` be a joint
harmonic: `l`, `l'` match, and `Φ ≠ 0` is `K`-highest of the lowest `K`-type weights and termwise
harmonic for `T` and `T.swap`. Then for every polynomial `P` there is a smooth compactly supported
`α` on the second group (an element of `Bumps ε'`) with `π(e_λ) P = π'(α') π(e_λ) Φ`, where
`α' g = α g⁻¹` and `e_λ` is the discrete series kernel. The inversion is the convention of
`DiscreteSeries.smear`; `α'` is again smooth with compact support.

This smoothing statement is used in place of Howe's duality theorem for real unitary pairs (R. Howe,
Transcending classical invariant theory). It is proved by Howe's argument
(`New.IsJointHarmonic.howe_argument`) instead of through irreducibility. -/
theorem exists_bump_integratedRep_eq (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) (P : MvPolynomial I ℂ) : ∃ α : Bumps ε',
    integratedRep π l.dsKernel (polyVector η P) = integratedRep π'
      (fun g : USign ε' ↦ α.val.val g⁻¹) (integratedRep π l.dsKernel Φ) := by
  -- Let `proj = π(e_λ) ∘ polyVector`, and let `smearΦ α` be `π'(g ↦ α g⁻¹)` applied to `proj Φ`.
  -- The polynomials that `proj` sends into the range of `smearΦ` satisfy the conditions of Howe's
  -- argument `IsJointHarmonic.howe_argument`, so every polynomial is among them.
  have hrep : IsUnitaryRep (Fintype.card I) π' fockInner := hp.column_rep.unitary_rep
  let proj : MvPolynomial I ℂ →ₗ[ℂ] fockSpace η :=
    (integratedRep π l.dsKernel).toLinearMap ∘ₗ polyVector η
  -- Integration by parts: `π(e_λ) = A ψ` for the generator `ψ = (-l).dsGenerator`, and
  -- `A f (Y v) = -A (Y f) v`. The generator is highest of weight `(-l).lowestKType` for `-l`.
  obtain ⟨A, hA, hA_parts⟩ :
      ∃ A : (-l).DsModule →ₗ[ℂ] fockSpace η →L[ℂ] fockSpace η,
        integratedRep π l.dsKernel = A (-l).dsGenerator ∧
        ∀ (Y : Matrix R R ℂ) (f : (-l).DsModule) (v : MvPolynomial I ℂ),
          A f (polyVector η (T.oscRows Y v)) = -A ((-l).dsAction Y f) (polyVector η v) :=
    exists_integration_by_parts (hΦ.hasLargeGap le_rfl) hp.unitary_rep hp.derives
  obtain ⟨hweight, hkill⟩ :
      (-l).IsKHighest (-l).dsAction (-l).lowestKType (-l).dsGenerator :=
    isKHighest_dsGenerator hΦ.hasGap_row.neg
  let smearΦ : Bumps ε' →ₗ[ℂ] fockSpace η :=
    .proj 1 ∘ₗ smear (fun g : USign ε' ↦ π' g (proj Φ)) (hrep.continuous (proj Φ))
  have h_smear (α : Bumps ε') :
      integratedRep π' (fun g ↦ α.val.val g⁻¹) (proj Φ) = smearΦ α := by
    simpa [smearΦ] using map_integratedRep hrep (integrable_bump_inv_smul _ α) (.id ℂ _) (proj Φ)
  suffices h_top : smearΦ.range.comap proj = ⊤ by
    obtain ⟨α, hα⟩ := h_top.ge (x := P) trivial
    exact ⟨α, hα.symm.trans (h_smear α).symm⟩
  refine hΦ.howe_argument _ ?_ ?_ ?_ ?_ ?_
  · -- Stable under the columns: if `proj y = smearΦ β`, differentiate `π'(exp tZ) (proj y)` at
    -- `t = 0` in two ways; the derivative moves onto `β` (`hasDerivAt_smear`). A general `Y` is
    -- `Z₁ + i Z₂` by `eq_unitaryLiePart_add_I_smul`.
    rintro Y y ⟨β, hβ⟩
    have hZ (Z : unitaryLie (signMatrix ε')) :
        proj (T.swap.oscRows Z y) = smearΦ (bumpDeriv (Z : Matrix C C ℂ) β) := by
      have h_orbit (g : USign ε') : π' g (proj y) =
          smear (fun x : USign ε' ↦ π' x (proj Φ)) (hrep.continuous (proj Φ)) β g := by
        simp [← hβ, ← h_smear β, map_integratedRep hrep (integrable_bump_inv_smul ..) (π' g)]
      have h_right : HasDerivAt (fun t : ℝ ↦ π' (expU (t • Z)) (proj y))
          (smearΦ (bumpDeriv Z.1 β)) 0 := by
        simpa [smearΦ, h_orbit] using
          hasDerivAt_smear _ β (hrep.continuous (proj Φ)) (hasDerivAt_expU Z 1 0)
      exact (hp.isDerivedAction_integratedRep hΦ Z y).unique h_right
    refine ⟨bumpDeriv Y β, ?_⟩
    rw [eq_unitaryLiePart_add_I_smul ε' Y]
    simp [map_add, hZ]
  · -- Contains `Φ`: a bump function that reproduces `e_{λ'}` fixes `proj Φ`.
    obtain ⟨α, hα⟩ : ∃ α : Bumps ε', ∀ g : USign ε',
        ∫ x : USign ε', α.val.val x⁻¹ * l'.dsKernel (x⁻¹ * g) = l'.dsKernel g :=
      (hΦ.swap.hasLargeGap le_rfl).exists_bump_conv_dsKernel
    have h_fix : integratedRep π' (fun g : USign ε' ↦ α.val.val g⁻¹) (proj Φ) = proj Φ :=
      hp.integratedRep_integratedRep_eq_self hΦ (integrable_bump_inv_smul _ α) hα
    exact ⟨α, (h_smear α).symm.trans h_fix⟩
  · -- If `Q` is highest of a weight outside `Λ + cone`, then `π(e_λ)` kills its derivatives.
    intro ν Q hQ hν Y
    have h_zero : proj (T.oscRows Y Q) = 0 := hp.integratedRep_oscRows_eq_zero hΦ hQ hν Y
    exact ⟨0, by simp [h_zero]⟩
  · -- By parts, the compact lowering operators of `l` move onto `ψ`, which they kill.
    intro a b hab hl P
    have h_zero : proj (T.oscRows.E b a P) = 0 := by
      simp [proj, hA, hA_parts, hkill b a hab.symm (by simpa using hl)]
    exact ⟨0, by simp [h_zero]⟩
  · -- By parts, `E a a` moves onto `ψ`, which has weight `-Λ`.
    intro a P
    have h_gap : l.HasGap _ := hΦ.hasGap_row
    have h_zero : proj (T.oscRows.E a a P - (l.lowestKType a : ℂ) • P) = 0 := by
      simp [proj, hA, hA_parts, hweight]
    exact ⟨0, by simp [h_zero]⟩

end New.OscillatorPair
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.BlockEmbeddings
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

variable [Fintype r]

/-- An invertible matrix x fixes every column of T, seen as the family `T.col`, if and only if
xT = T. -/
lemma mem_stabilizer_col_iff {x : GL n R} :
    x ∈ MulAction.stabilizer (GL n R) T.col ↔ x.val * T = T := by
  -- the columns of `x * T` are the images of those of `T` under `x`
  change (x.val * T)ᵀ = Tᵀ ↔ _
  exact transpose_inj

/-- For the order `False < True` on propositions, the level `· ∉ s` of `j` is below that of `i`
exactly when `j` is in `s` and `i` is not. -/
lemma notMem_lt_notMem_iff {α : Type*} {s : Set α} {i j : α} :
    (j ∉ s) < (i ∉ s) ↔ j ∈ s ∧ i ∉ s := by
  grind [lt_iff_le_not_ge, le_Prop_eq]

attribute [local instance] Prop.linearOrder

/-- The opposite parabolic: the image under g ↦ (gᵀ)⁻¹ of the block upper triangular group
`New.parabolic` for the level function that is false on the image of u and true elsewhere. -/
def rangeParabolic (u : r ↪ n) : Subgroup (GL n R) :=
  (parabolic (· ∉ range u)).map invTransposeGL.toMonoidHom

omit [Fintype r] in
/-- The opposite parabolic `rangeParabolic u` consists of the invertible matrices x whose entries
with row in the image of u and column outside it vanish. -/
lemma mem_rangeParabolic_iff (u : r ↪ n) {x : GL n R} :
    x ∈ rangeParabolic u ↔ ∀ i : r, ∀ j ∉ range u, x (u i) j = 0 := by
  rw [rangeParabolic, Subgroup.mem_map_equiv, ← inv_mem_iff, ← map_inv]
  -- the inverse transpose of `x⁻¹` is `xᵀ`, and `xᵀ` is to be block upper triangular
  have h_val : (invTransposeGL.symm x⁻¹).val = x.valᵀ :=
    congrArg (fun y : GL n R ↦ y.valᵀ) (inv_inv x)
  change (invTransposeGL.symm x⁻¹).val.BlockTriangular (· ∉ range u) ↔ _
  rw [h_val]
  refine ⟨fun hx i j hj ↦ hx (notMem_lt_notMem_iff.2 ⟨mem_range_self i, hj⟩), fun hx k j hjk ↦ ?_⟩
  obtain ⟨⟨i, rfl⟩, hk⟩ := notMem_lt_notMem_iff.1 hjk
  exact hx i k hk

attribute [local simp] _root_.GRHReadable.New.extendGL
/-- For x in the opposite parabolic (entries with row in the image of u and column outside it
vanish), the rows of x T indexed by u are the u-block of x times the rows of T indexed by u; here
f selects columns of T. -/
lemma submatrix_mul_of_mem_rangeParabolic (u : r ↪ n) {x : GL n R} {f : ι → n'}
    (hx : x ∈ rangeParabolic u) :
    (x.val * T).submatrix u f = x.val.submatrix u u * T.submatrix u f := by
  ext i j
  -- in `∑ k, x (u i) k * T k (f j)` the terms with `k` outside the image of `u` vanish
  have h_zero (k : n) (hk : k ∉ range u) : x (u i) k * T k (f j) = 0 := by
    simp [(mem_rangeParabolic_iff u).1 hx i k hk]
  exact (Fintype.sum_of_injective u u.injective _ _ h_zero fun _ ↦ rfl).symm

end New

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Dual
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Duality of integral GL(n) representations, mixed weights and the Cartan product

The integral representations of `∏_τ GL(n_τ)` act on lattices with bases of products of minors, and
a weight `κ` counts the columns of each height. For the reversed weight `κ'_τ(h) = κ_τ(|n_τ| - h)`,
the representation of weight `κ` composed with `g ↦ g⁻¹ᵀ` is that of weight `κ'` twisted by a power
of the determinant, through a unimodular, isometric, equivariant integer matrix. With this matrix,
the representation of mixed weight with positive part `kp` and negative part `km` embeds integrally
into the tensor product of the representation of weight `kp` with that of weight `km` composed with
`g ↦ g⁻¹ᵀ`. For a splitting `ε : N ⊕ m ≃ n` of the letters, this embedding sends the Cartan product
of vectors of weights `kp` and `km` to their tensor, and the squared norm of the product is
multiplicative. Finally, the representations of `GL n` with parameters `l` and `-l` are paired
invariantly by an integer matrix.

## Main definitions and results

* `New.GL.exists_star_matrix`: the product of the Hodge stars of the columns, a signed bijection
  between basis tensors that replaces each column by its complement.
* `New.GL.exists_int_duality_matrix`: the integer matrix by which the star maps one Weyl module to
  the other.
* `New.GL.IsDualIsometry`, `New.exists_isDualIsometry`: this matrix is unimodular, isometric and
  equivariant; `New.exists_dual_isometry` states these properties as one conjunction.
* `New.GL.MixedCartanEmbedding`: the integer matrix of the embedding and the four properties asked
  of it; `New.GL.weylEvalAt` is the evaluation vector at the array `New.permArray` of a map of rows.
* `New.mixedWeight`: the weight with `kp τ i + km τ (card n - i)` columns of height `i`.
* `New.nonempty_mixedCartanEmbedding`, `New.mixedCartan`: such an embedding exists for this weight,
  and a chosen one.
* `New.Rows.cartanProduct`: the product; `New.Rows.mixedCartan_mulVec_cartanProduct`: `mixedCartan`
  sends it to the tensor of the factors.
* `New.exists_isDualPairing_of_isHCParam`: the pairing is invariant and computes `New.ofAlgForm` at
  `-l`. It is invertible up to the hook number. It is isometric for the Gram norms `New.weylNormSq`.

Notions from other files:
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.nablaFamily`: The module of Borel semi-invariant polynomials of weight `New.diagramWeight`,
  in which `New.nablaBasis` gives coordinates (`New.sum_coords_nablaBasis`).
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ.
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.weylEval`: The vector of values of the basis minor products at an array y.

## Relation to the literature

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. Here
the results are stated for products of GL_n. The duality and the Cartan map are given by integer
matrices that are isometric and equivariant over fields of characteristic 0. The duality has an
integral inverse and the Cartan map has an integral left inverse. Source: Fulton, Harris,
Representation Theory, 1991, section 15.5; Jantzen 2003; for Jacobi's identity, Grinberg, An
Introduction to Algebraic Combinatorics, Thm 6.4.48.
-/

namespace New

/-!
## A unimodular isometry between the Weyl lattices of dual weights

Coordinates refer to the basis `New.nablaBasis` of products of minors, indexed by
`New.WeylIndexFamily`, and `New.weylGram` is the Gram matrix. Throughout, `rankAt n τ` is `|n_τ|`,
the number of rows at `τ`, and `e'` is the enumeration `e` reversed. The diagrams `κ` and `κ'` are
complementary if `κ'_τ(h) = κ_τ(|n_τ| - h)` for `1 ≤ h < |n_τ|`. Basis tensors are indexed by
`New.ColumnFilling`, and the Weyl modules lie in the tensors through `New.fillingMatrix`.
-/

section Duality

open _root_.ComplexOrder _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.«GL» _root_.SetLike _root_.Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

/-- Jacobi's formula for complementary minors: split the indices by `ρ` and permute the rows by
`π`; for invertible `A`, the minor of `A` on the second part is, up to the sign of `π`,
`det A` times the minor of `A⁻¹ᵀ` on the first part. -/
lemma GL.sign_mul_det_complementary_minor {R m a b : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {A : Matrix m m R} (hA : IsUnit A.det)
    (ρ : a ⊕ b ≃ m) (π : Equiv.Perm m) :
    π.sign * (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
  -- Multiply `B`, the rearranged `A`, by `M`, whose columns are columns of `B⁻¹` on the first part
  -- and unit vectors on the second; `M` and `B * M` are block triangular.
  let B : Matrix (a ⊕ b) (a ⊕ b) R := (A.submatrix π id).submatrix ρ ρ
  let M : Matrix (a ⊕ b) (a ⊕ b) R := ((A⁻¹ᵀ.submatrix (π ∘ ρ ∘ .inl) ρ).fromRows (fromCols 0 1))ᵀ
  have hB : B.det = π.sign * A.det := by rw [det_submatrix_equiv_self, det_permute]
  have hM : M.det = (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
    rw [det_transpose, ← (submatrix _ _ ρ).fromCols_toCols, fromRows_fromCols_eq_fromBlocks,
      det_fromBlocks_zero₂₁, det_one, mul_one]
    rfl
  have hBM : B * M = fromBlocks 1 B.toBlocks₁₂ 0 (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)) := by
    ext (s | s) (t | t)
    · simp [B, M, transpose_fromRows, hA, Matrix.one_apply]
    · simp [B, M, mul_apply, toBlocks₁₂, Matrix.one_apply]
    · simp [B, M, transpose_fromRows, hA]
    · simp [B, M, mul_apply, toBlocks₁₂, Matrix.one_apply]
  have h_det : (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det = B.det * M.det := by
    rw [← det_mul, hBM, det_fromBlocks_zero₂₁, det_one, one_mul]
  -- The sign of `π` squares to `1`.
  rw [h_det, hB, hM, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

omit [Fintype Φ] in
/-- For an enumeration `e` of the rows, every family `A` of square matrices is the square part
`New.GL.squarePart e y` of some array `y`, the family whose matrix at `τ` has the entry
`y ((τ, a), e_τ b)` at `(a, b)`. -/
lemma GL.exists_squarePart_eq {R : Type} [CommRing R] (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (A : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    ∃ y : (Σ τ : Φ, n τ) × ℕ → R, squarePart e y = A := by
  refine ⟨fun ⟨⟨τ, b⟩, t⟩ ↦ ∑ a with e τ a = t, A τ b a, ?_⟩
  ext τ b a
  simp [squarePart, Fin.val_inj, filter_eq']

/-- The value at `(τ, 0)` of the weight of the diagram `κ` counts the columns of height `h` with
`0 < h < N τ`; the factor `min 1 h` drops the term `h = 0`. -/
lemma GL.diagramWeight_zero_eq_sum_min_mul (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ : Φ) :
    diagramWeight N κ (τ, 0) = ∑ h : Fin (N τ), min 1 (h : ℕ) * κ τ h := by
  have h_Ioo : Ioo 0 (N τ) = {h ∈ range (N τ) | 0 < h} := by grind
  rw [diagramWeight_apply, h_Ioo, sum_filter, sum_range]
  refine sum_congr rfl ?_
  rintro ⟨_ | h, -⟩ - <;> simp

variable [DecidableEq Φ]

lemma GL.map_intCast_mul {R a b c : Type*} [CommRing R] [Fintype b] (A : Matrix a b ℤ)
    (B : Matrix b c ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

/-- If `c'` counts the columns of the diagram complementary to that of `c`, then `c` counts those
of the diagram complementary to that of `c'`. -/
lemma GL.complementary_columns_symm {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) : ∀ h ∈ Ico 1 N, c h = c' (N - h) := by
  intro h hh
  rw [hc _ (by grind), Nat.sub_sub_self (mem_Ico.1 hh).2.le]

/-- A product over the columns of a diagram with `c h` columns of height `h < N` may be taken over
those of the complementary diagram, which has `c' h = c (N - h)` columns of height `h`: the factors
of matching columns agree, and the factors of empty columns are `1`. -/
lemma GL.prod_columns_eq_prod_complementary {M : Type*} [CommMonoid M] {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) (f : ∀ h : Fin N, Fin (c h) → M)
    (f' : ∀ h : Fin N, Fin (c' h) → M)
    (h_match : ∀ (h h' : Fin N) (j : Fin (c h)) (j' : Fin (c' h')),
      (h : ℕ) + h' = N → (j : ℕ) = j' → f h j = f' h' j')
    (h_empty : ∀ (h : Fin N) (j : Fin (c h)), (h : ℕ) = 0 → f h j = 1)
    (h_empty' : ∀ (h : Fin N) (j : Fin (c' h)), (h : ℕ) = 0 → f' h j = 1) :
    ∏ h : Fin N, ∏ j : Fin (c h), f h j = ∏ h : Fin N, ∏ j : Fin (c' h), f' h j := by
  -- Negation in `Fin N` fixes the height `0` and sends a positive height `h` to `N - h`.
  refine prod_equiv (.neg _) (by simp) ?_
  rintro ⟨_ | h, hh⟩ -
  · simp [Fin.neg_def, h_empty, h_empty']
  · let h' : Fin N := -⟨h + 1, hh⟩
    have h_neg : (h' : ℕ) = N - (h + 1) := by simp [h', Fin.neg_def, Nat.mod_eq_of_lt, hh.pos]
    have h_card : c (h + 1) = c' h' := by rw [h_neg, complementary_columns_symm hc _ (by grind)]
    exact Fintype.prod_equiv (finCongr h_card) _ _ fun j ↦ h_match ⟨h + 1, hh⟩ h' j _ (by grind) rfl

/-- The increasing sequence of the indices outside an increasing sequence. -/
noncomputable def columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    IncreasingMap N b :=
  have h_card : #(univ.image I.val)ᶜ = b := by
    simp [card_compl, card_image_of_injective _ I.property.injective, ← hab]
  ⟨(univ.image I.val)ᶜ.orderEmbOfFin h_card, OrderEmbedding.strictMono _⟩

lemma range_columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    Set.range (columnComplement hab I).val = (Set.range I.val)ᶜ := by
  simp [columnComplement]

lemma columnComplement_injective {N a b : ℕ} (hab : a + b = N) :
    (columnComplement hab : IncreasingMap N a → IncreasingMap N b).Injective := by
  intro I I' h_eq
  refine Subtype.ext ((StrictMono.range_inj I.property I'.property).1 (compl_injective ?_))
  rw [← range_columnComplement hab, ← range_columnComplement hab, h_eq]

/-- The rule of the Hodge star on one column. Number the columns by `e` and the rows by `pos`, and
let `I` be an increasing sequence of `a` row numbers. There is a sign `u` such that for every
invertible `A`, `u` times the minor of `A` on the rows outside `I` and the first `b` columns is
`det A` times the minor of `A⁻¹ᵀ` on the rows `I` and the last `a` columns in reverse order.

This is Jacobi's identity for complementary minors of a matrix and its inverse, for an arbitrary set
of rows and an initial segment of columns, with a sign that is independent of `A` but not
computed. -/
lemma GL.exists_sign_minor_columnComplement {m : Type*} [Fintype m] [DecidableEq m] {N a b : ℕ}
    (hab : a + b = N) (e pos : m ≃ Fin N) (I : IncreasingMap N a) :
    ∃ u : ℤˣ, ∀ {R : Type} [CommRing R] {A : Matrix m m R}, IsUnit A.det →
      (u : ℤ) * (A.submatrix (pos.symm ∘ (columnComplement hab I).val)
          (e.symm ∘ Fin.castLE (Nat.le_of_add_left_le hab.le))).det =
        A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val)
          (e.symm ∘ Fin.rev ∘ Fin.castLE (Nat.le_of_add_right_le hab.le))).det := by
  -- `ρ` splits the columns into the last `a` and the first `b`, and `σ` splits the rows into `I`
  -- and its complement; `u` is the sign of the permutation between them in Jacobi's formula.
  let ρ : Fin a ⊕ Fin b ≃ m := ((Equiv.refl (Fin a)).sumCongr Fin.revPerm).trans
    (((finSumFinEquiv.trans (finCongr hab)).trans Fin.revPerm).trans e.symm)
  have h_inl (t : Fin a) : ρ (.inl t) = e.symm (Fin.castLE (by omega) t).rev := by
    simp [ρ, Fin.ext_iff]
  have h_inr (t : Fin b) : ρ (.inr t) = e.symm (Fin.castLE (by omega) t) := by
    have h_index : N - (a + (b - (t + 1)) + 1) = t := by omega
    simp [ρ, Fin.ext_iff, h_index]
  let I' : IncreasingMap N b := columnComplement hab I
  have h_bij : (Sum.elim I.val I'.val).Bijective := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [hab]⟩
    rw [← Set.range_eq_univ, Set.Sum.elim_range, range_columnComplement, Set.union_compl_self]
  let σ : Fin a ⊕ Fin b ≃ m := (Equiv.ofBijective _ h_bij).trans pos.symm
  let π : Equiv.Perm m := ρ.symm.trans σ
  have h_rows (s : Fin a ⊕ Fin b) : π (ρ s) = pos.symm (Sum.elim I.val I'.val s) := by simp [π, σ]
  refine ⟨π.sign, fun {R} _ {A} hA ↦ ?_⟩
  have h_jacobi : π.sign * (A.submatrix (pos.symm ∘ I'.val) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val) (ρ ∘ Sum.inl)).det := by
    simpa [Function.comp_def, h_rows] using sign_mul_det_complementary_minor hA ρ π
  simpa only [Function.comp_def, h_inl, h_inr] using h_jacobi

/-- For complementary diagrams `κ`, `κ'`, the filling of `κ'` whose column of height `h' > 0` is the
complement of the matching column of `T`, of height `|n_τ| - h'`. Columns of height `0` are
empty. -/
noncomputable def fillingComplement
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) : ColumnFilling n κ' :=
  fun (τ : Φ) (h' : Fin (rankAt n τ)) (j : Fin (κ' τ h')) ↦
  if h_zero : (h' : ℕ) = 0 then ⟨Fin.elim0 ∘ Fin.cast h_zero, fun s ↦ (Fin.cast h_zero s).elim0⟩
  else columnComplement (a := rankAt n τ - h') (Nat.sub_add_cancel h'.is_le')
    (T τ ⟨rankAt n τ - h', by omega⟩
      (Fin.cast (hκ τ h' (mem_Ico.2 ⟨Nat.pos_of_ne_zero h_zero, h'.isLt⟩)) j))

omit [Fintype Φ] [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in
/-- The column `j` of height `h'` of the complementary filling is the complement of the column `j`
of height `h`, when `h + h' = |n_τ|`. -/
lemma fillingComplement_apply
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) {τ : Φ} {h h' : Fin (rankAt n τ)} {j : Fin (κ τ h)}
    {j' : Fin (κ' τ h')} (hh : (h : ℕ) + h' = rankAt n τ) (hj : (j : ℕ) = j') :
    fillingComplement hκ T τ h' j' = columnComplement hh (T τ h j) := by
  obtain ⟨h, h_lt⟩ := h
  obtain ⟨j, j_lt⟩ := j
  obtain rfl : h = rankAt n τ - h' := Nat.eq_sub_of_add_eq hh
  obtain rfl : j = j' := hj
  exact dite_eq_right (by omega)

omit [∀ τ, DecidableEq (n τ)] in
/-- For complementary diagrams `κ`, `κ'`, replacing every column by its complement
(`New.fillingComplement`) is a bijection from the fillings of `κ` to those of `κ'`. -/
lemma fillingComplement_bijective
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    (fillingComplement hκ).Bijective := by
  -- It is injective, and so is the map in the other direction; both sets are finite.
  have h_injective {c c' : Φ → ℕ → ℕ}
      (hc : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), c' τ h = c τ (rankAt n τ - h)) :
      (fillingComplement hc : ColumnFilling n c → ColumnFilling n c').Injective := by
    intro T T' hT
    ext τ h j : 3
    by_cases h_zero : (h : ℕ) = 0
    · exact Subtype.ext (funext fun s ↦ (Fin.cast h_zero s).elim0)
    let h' : Fin (rankAt n τ) := ⟨rankAt n τ - h, by omega⟩
    have hh : (h : ℕ) + h' = rankAt n τ := Nat.add_sub_of_le h.is_le'
    have h_card : c τ h = c' τ h' := complementary_columns_symm (hc τ) h (by grind)
    refine columnComplement_injective hh ?_
    rw [← fillingComplement_apply hc T (j' := Fin.cast h_card j) hh rfl, hT,
      fillingComplement_apply hc T' hh rfl]
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨h_injective hκ, le_antisymm ?_ ?_⟩
  · exact Fintype.card_le_of_injective _ (h_injective hκ)
  · exact Fintype.card_le_of_injective _ (h_injective fun τ ↦ complementary_columns_symm (hκ τ))

/-- The product of the Hodge stars of all columns. Let `κ`, `κ'` be complementary diagrams and `e'`
the enumeration `e` of the rows reversed. There is an integer matrix `P` from the basis tensors of
`κ'` to those of `κ`, with `Pᵀ P = 1`, such that the following holds over every commutative ring.
If the square part `g` of the array `y` for `e` is invertible and the square part of `z` for `e'`
is `g⁻¹ᵀ`, then `P` sends the tensor of `y` to `∏_τ det (g_τ)^(λ_τ)` times the tensor of `z`, where
`λ_τ` is the value at `(τ, 0)` of the weight of `κ`. -/
lemma GL.exists_star_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ,
      Pᵀ * P = 1 ∧
      ∀ (R : Type) [CommRing R] (y z : (Σ τ : Φ, n τ) × ℕ → R),
        (∀ τ : Φ, IsUnit (squarePart e y τ).det) →
        (∀ τ : Φ, squarePart e' z τ = (squarePart e y τ)⁻¹ᵀ) →
        P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y =
          (∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            fillingMatrixOver R n κ *ᵥ weylEval n κ z := by
  -- `P` is the signed bijection that takes the complement of each column, with the product of the
  -- signs `u` in Jacobi's formula. The exponent `min 1 h` drops the empty columns (`h = 0`), which
  -- go to empty columns and not to columns of full height.
  choose u hu using fun (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) ↦
    exists_sign_minor_columnComplement (Nat.add_sub_of_le h.is_le') (e τ) (rowEquivFin n τ) I
  let sign (T : ColumnFilling n κ) : ℤˣ :=
    ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), u τ h (T τ h j) ^ min 1 (h : ℕ)
  let P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ :=
    of fun T T' ↦ if fillingComplement hκ T = T' then (sign T : ℤ) else 0
  refine ⟨P, ?_, fun R _ y z hy hz ↦ ?_⟩
  · ext T T'
    obtain ⟨S, rfl⟩ := (fillingComplement_bijective hκ).surjective T
    obtain ⟨S', rfl⟩ := (fillingComplement_bijective hκ).surjective T'
    simp [P, mul_apply, one_apply, (fillingComplement_bijective hκ).injective.eq_iff, eq_comm]
  ext T
  -- The minor of an array `x` on the rows listed by a column `I` at `τ`.
  let col (x : (Σ τ : Φ, n τ) × ℕ → R) (τ : Φ) {k : ℕ} (I : IncreasingMap (rankAt n τ) k) : R :=
    eval x (minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val))
  -- Jacobi's formula in one column, read on the arrays of coordinates.
  have h_column (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      (u τ h I : R) * col y τ (columnComplement (Nat.add_sub_of_le h.is_le') I) =
        (squarePart e y τ).det * col z τ I := by
    have h_jacobi := hu τ h I (hy τ)
    rw [← hz τ] at h_jacobi
    simpa [col, RingHom.map_det, submatrix, Matrix.map, minor, squarePart, h_rev, -Fin.val_rev]
      using h_jacobi
  -- The complements of the columns of `T` are the columns of the complementary filling.
  have h_reindex (τ : Φ) :
      ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
          col y τ (columnComplement (Nat.add_sub_of_le h.is_le') (T τ h j)) ^ min 1 (h : ℕ) =
        ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ' τ h), col y τ (fillingComplement hκ T τ h j) := by
    refine prod_columns_eq_prod_complementary (hκ τ) _ _ ?_ (fun h j h_zero ↦ by simp [h_zero]) ?_
    · intro ⟨h, h_lt⟩ ⟨h', h'_lt⟩ j j' (hh : h + h' = rankAt n τ) hj
      obtain rfl : h' = rankAt n τ - h := by omega
      have h_min : min 1 h = 1 := by omega
      simp [h_min, fillingComplement_apply hκ T hh hj]
    · rintro ⟨_, h_lt⟩ j rfl
      simp [col, minor]
  -- An empty minor is `1`, so the exponent `min 1 h` does not change a minor of size `h`.
  have h_empty (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      col z τ I ^ min 1 (h : ℕ) = col z τ I := by
    obtain ⟨_ | h, hh⟩ := h <;> simp [col, minor]
  have h_filling (x : (Σ τ : Φ, n τ) × ℕ → R) {c : Φ → ℕ → ℕ} (S : ColumnFilling n c) :
      eval x (fillingPoly R S) =
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (c τ h), col x τ (S τ h j) := by
    simp only [fillingPoly, tableauPoly, map_prod]
    rfl
  calc (P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y) T
    _ = (sign T : R) * eval y (fillingPoly R (fillingComplement hκ T)) := by
      simp [P, mulVec, dotProduct, ← fillingMatrixOver_mulVec_weylEval, apply_ite]
    _ = ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((squarePart e y τ).det * col z τ (T τ h j)) ^ min 1 (h : ℕ) := by
      simp only [sign, Units.coe_prod, Units.val_pow_eq_pow_val, Int.cast_prod, Int.cast_pow,
        h_filling, ← h_reindex, ← prod_mul_distrib, ← _root_.mul_pow, h_column]
    _ = ((∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ weylEval n κ z) T := by
      simp [fillingMatrixOver_mulVec_weylEval, _root_.mul_pow, h_empty, prod_mul_distrib, ← pow_mul,
        prod_pow_eq_pow_sum, diagramWeight_zero_eq_sum_min_mul, h_filling]

/-- The star maps one Weyl module to the other. Let `κ`, `κ'` be complementary diagrams and `e'`
the enumeration `e` of the rows reversed. There are an integer matrix `P` between the basis tensors,
with `Pᵀ P = 1`, and an integer matrix `J`, from coordinates of weight `κ'` to those of weight `κ`,
that is the restriction of `P` along the embeddings `New.fillingMatrix`. Over every commutative ring
and for every invertible `g`, `J S_κ'(g) ev_e = ∏_τ det (g_τ)^(λ_τ) S_κ(g⁻¹ᵀ) ev_{e'}`. Here `S` is
`New.schur`, `ev_e` is the evaluation vector at the frame `permArray e`, and `λ_τ` is the value at
`(τ, 0)` of the weight of the diagram `κ`. -/
lemma GL.exists_int_duality_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ)
      (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ),
      Pᵀ * P = 1 ∧
      fillingMatrix n κ * J = P * fillingMatrix n κ' ∧
      ∀ (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R), (∀ τ : Φ, IsUnit (g τ).det) →
        J.map (Int.cast : ℤ → R) *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
          (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ weylEval n κ (permArray e') := by
  -- `J` is the star `P` on tensors, followed by an integral left inverse `Q` of the embedding.
  obtain ⟨P, hP, hP_rule⟩ := exists_star_matrix e e' h_rev hκ
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ,
      Q * fillingMatrix n κ = 1 := exists_fillingMatrix_leftInverse
  have h_left (R : Type) [CommRing R] (v : WeylIndexFamily n κ → R) :
      Q.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ *ᵥ v = v := by
    simp [← map_intCast_mul, hQ]
  have h_tensor (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
      (hg : ∀ τ : Φ, IsUnit (g τ).det) :
      P.map (Int.cast : ℤ → R) *ᵥ
          fillingMatrixOver R n κ' *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
        (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ
            weylEval n κ (permArray e') := by
    obtain ⟨z, hz⟩ := exists_squarePart_eq e' fun τ : Φ ↦ (g τ)⁻¹ᵀ
    obtain ⟨y, rfl⟩ := exists_squarePart_eq e g
    rw [← hz, schur_squarePart_mulVec, schur_squarePart_mulVec]
    exact hP_rule R y z hg (congrFun hz)
  refine ⟨P, Q * (P * fillingMatrix n κ'), hP, map_injective (Int.cast_injective (α := ℂ)) ?_,
    fun R _ g hg ↦ ?_⟩
  · -- Compare both sides over `ℂ` on the vectors `S(g) ev_e`, which span the Weyl module.
    refine toLin'.injective (ext_schur_weylEval e fun g ↦ ?_)
    have hg (τ : Φ) : IsUnit (g τ).val.det := (isUnit_iff_isUnit_det _).1 (g τ).isUnit
    simp only [toLin'_apply, map_intCast_mul, ← mulVec_mulVec, h_tensor ℂ _ hg, mulVec_smul, h_left]
  · simp only [map_intCast_mul, ← mulVec_mulVec, h_tensor R g hg, mulVec_smul, h_left]

/-- For an enumeration `e` of the rows, the integer matrix `J`, from coordinates of weight `κ'` to
those of weight `κ`, identifies the lattice of weight `κ'` with that of weight `κ` composed with
`g ↦ g⁻¹ᵀ` (this is the dual only over `ℚ`, since the Gram matrix is not unimodular): it is
unimodular and isometric for the Gram matrices `New.weylGram`, sends the evaluation vector at the
frame `e` to that at the reversed frame, and intertwines `g` with its inverse transpose up to a
power of the determinant. -/
structure GL.IsDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ) : Prop where
  /-- `J` has a two-sided integer inverse. -/
  exists_inv : ∃ K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ, J * K = 1 ∧ K * J = 1
  /-- `J` is an isometry for the Gram matrices: `Jᵀ G_κ J = G_κ'`. -/
  gram_eq : Jᵀ * weylGram n κ * J = weylGram n κ'
  /-- Over a field of characteristic zero, `J` sends the evaluation vector at the frame `e` to
  that at the reversed frame. -/
  mulVec_weylEval (R : Type) [Field R] [CharZero R] :
    J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) =
      weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a).rev)
  /-- Over a field of characteristic zero, `S_κ(g⁻¹ᵀ) J = ∏_τ det (g_τ)^(-d_τ) J S_κ'(g)` for
  invertible `g`, where `S` is `New.schur` and `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. -/
  equivariant {R : Type} [Field R] [CharZero R] (g : ∀ τ : Φ, GL (n τ) R) :
    schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
      J.map (Int.cast : ℤ → R) * weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g

/-- Suppose `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|` at every place `τ`. Then for every
enumeration `e` of the rows there is an integer matrix `J`, from coordinates of weight `κ'` to those
of weight `κ`, with the properties `New.GL.IsDualIsometry`. That is, `J` is unimodular and isometric
for the Gram matrices, sends the evaluation vector at the frame `e` to that at the reversed frame,
and intertwines `g` with its inverse transpose up to a power of the determinant. This is the
description of the dual of a Weyl module by the Hodge star in each column. -/
lemma exists_isDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ, IsDualIsometry e J := by
  -- `e'` is the enumeration `e` reversed; reversal is symmetric, and so is the relation `hκ`.
  obtain ⟨e', h_rev⟩ : ∃ e' : ∀ τ, n τ ≃ Fin (rankAt n τ), ∀ τ a, e' τ a = (e τ a).rev :=
    ⟨fun τ ↦ (e τ).trans Fin.revPerm, fun _ _ ↦ rfl⟩
  -- Up to a power of `det g`, `J` and `K` turn `g` into `g⁻¹ᵀ` on the vectors `S(g) ev`, which
  -- span (`ext_schur_weylEval`); so `J * K = 1`, `K * J = 1` and the rule are checked on these
  -- vectors.
  obtain ⟨P, J, hP, hPJ, hJ⟩ := exists_int_duality_matrix e e' h_rev hκ
  obtain ⟨-, K, -, -, hK⟩ := exists_int_duality_matrix e' e (by simp [h_rev])
    fun τ ↦ complementary_columns_symm (hκ τ)
  -- The exponents of the determinant in `hJ` and `hK` agree.
  have h_exp (τ : Φ) : diagramWeight (rankAt n) κ (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have h_exp' (τ : Φ) : diagramWeight (rankAt n) κ' (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp +contextual [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hκ, sum_Ico_reflect]
  -- Identities of integer matrices are checked over `ℂ`.
  have hJK : J * K = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e' ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have hKJ : K * J = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have h_ev (R : Type) [Field R] :
      J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') := by
    simpa using hJ R 1
  have h_rule (R : Type) [Field R] [CharZero R] (g : ∀ τ, GL (n τ) R) :
      schur κ (fun τ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
        J.map (Int.cast : ℤ → R) *
          weylRep κ' (fun τ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
    refine toLin'.injective (ext_schur_weylEval e ?_)
    simp +contextual [hJ, h_exp, Units.smul_def, Matrix.mul_inv_rev, -Nat.cast_sum,
      GeneralLinearGroup.det_ne_zero, weylRep, mul_pow, prod_mul_distrib, smul_smul,
      prod_eq_zero_iff]
  refine ⟨J, ⟨K, hJK, hKJ⟩, ?_, fun R _ _ ↦ by simpa only [h_rev] using h_ev R, h_rule _⟩
  -- Isometry: the Gram matrices are restricted from tensors, and `J` is the restriction of `P`,
  -- which has `Pᵀ P = 1`.
  rw [← fillingMatrix_transpose_mul_self, ← fillingMatrix_transpose_mul_self]
  calc Jᵀ * ((fillingMatrix n κ)ᵀ * fillingMatrix n κ) * J
    _ = (fillingMatrix n κ * J)ᵀ * (fillingMatrix n κ * J) := by simp [Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * (Pᵀ * P) * fillingMatrix n κ' := by simp [hPJ, Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * fillingMatrix n κ' := by rw [hP, Matrix.mul_one]

end Duality

/-!
## Integral embedding of a mixed weight into a tensor product with an inverse-transpose twist

The embedding is the product of the multiplication table `New.GL.comulMatrix` of the bases of minor
products and the duality matrix of `New.exists_isDualIsometry`. Here `WeylIndex n κ` is
`WeylIndexFamily (fun _ : Φ ↦ n) κ`, with the same rows `n` at every place.
-/

section MixedCartan

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.Fintype _root_.GRHReadable.New.«GL»

variable {Φ : Type _} (n : Type _) [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  (kp km l : Φ → ℕ → ℕ)

/-- The column multiplicity function sending (τ,i) to kp_τ(i) + km_τ(|n|−i), with truncated
subtraction of natural numbers. -/
abbrev mixedWeight (τ : Φ) (i : ℕ) : ℕ := kp τ i + km τ (Fintype.card n - i)

/-- The vector of values of the basis of weight `κ` (`New.weylEval`) at the array over `R` that
has, for every index `τ`, a `1` in row `(τ, a)` and column `p (equivFin n a)` and `0` elsewhere
(`New.permArray`). -/
noncomputable abbrev GL.weylEvalAt (R : Type) [CommRing R] (κ : Φ → ℕ → ℕ)
    (p : Fin (Fintype.card n) → ℕ) : WeylIndex n κ → R :=
  weylEval (R := R) (fun _ : Φ ↦ n) κ (permArray fun (_ : Φ) (a : n) ↦ p (Fintype.equivFin n a))

/-- For rows `n` and weights `kp`, `km` and `l`, the integer matrix `M` embeds the lattice of weight
`l` into the tensor product of those of weights `kp` and `km`: it has an integral left inverse, is
an isometry for the Gram matrices, and over every field of characteristic zero it matches the
evaluation vectors and intertwines the Schur matrices up to a determinant power. -/
structure GL.MixedCartanEmbedding where
  /-- The integer matrix `M` from the basis of weight `l` to the tensor product of the bases of
  weights `kp` and `km`. -/
  matrix : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n l) ℤ
  /-- `M` has an integral left inverse. -/
  hasLeftInv : HasLeftInv matrix
  /-- `M` is an isometry for the Gram matrices: the tensor product of those of `kp` and `km` pulls
  back to that of `l`. -/
  gram_eq :
    matrixᵀ * weylGram (fun _ : Φ ↦ n) kp ⊗ₖ weylGram (fun _ : Φ ↦ n) km * matrix =
      weylGram (fun _ : Φ ↦ n) l
  /-- Over a field of characteristic zero, M ev₁ = ev₁ ⊗ ev_{w₀}: `M` sends the evaluation vector
  `New.GL.weylEvalAt` of weight `l` at the identity to the tensor of that of weight `kp` at the
  identity and that of weight `km` at the reversal w₀. Here `(vecMulVec x y).vec` has the entry
  `x j * y i` at `(i, j)`. -/
  top (R : Type) [Field R] [CharZero R] :
      matrix.map ((↑) : ℤ → R) *ᵥ weylEvalAt n R l Fin.val =
        (vecMulVec (weylEvalAt n R km fun i : Fin (Fintype.card n) ↦ (i.rev : ℕ))
          (weylEvalAt n R kp Fin.val)).vec
  /-- Over a field of characteristic zero, `M` intertwines the Schur matrix of `g` for `l`, twisted
  by ∏_τ det(g_τ)^(-∑_{1 ≤ i < |n|} km τ i), with S_kp(g) ⊗ S_km(g⁻ᵀ). This identity of matrices is
  stated after applying both sides to an arbitrary vector `v`. -/
  intertwines {R : Type} [Field R] [CharZero R] (g : Φ → GL n R)
    (v : WeylIndexFamily (fun _ : Φ ↦ n) l → R) :
      matrix.map ((↑) : ℤ → R) *ᵥ
          weylRep l (fun τ : Φ ↦ -((∑ i ∈ Ico 1 (Fintype.card n), km τ i : ℕ) : ℤ)) g *ᵥ v =
        schur kp (fun τ : Φ ↦ (g τ : Matrix n n R)) ⊗ₖ schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
          matrix.map ((↑) : ℤ → R) *ᵥ v

/-- For rows `n` and column multiplicities `kp`, `km`, let `mixedWeight n kp km` be the weight with
`kp τ i + km τ (card n - i)` columns of height `i` (truncated subtraction). Then there is an integer
matrix embedding its lattice into the tensor product of the lattices of weights `kp` and `km`, in
the sense of `New.GL.MixedCartanEmbedding`. That is, the matrix has an integral left inverse, is an
isometry for the Gram matrices, and over every field of characteristic zero matches the evaluation
vectors and intertwines the Schur matrices up to a power of the determinant. -/
lemma nonempty_mixedCartanEmbedding :
    Nonempty (MixedCartanEmbedding n kp km (mixedWeight n kp km)) := by
  -- Let `kc` be `km` with reversed columns, so that `mixedWeight n kp km` is `kp + kc`. A witness
  -- is `(1 ⊗ J) * C`: the transposed multiplication matrix `C = comulMatrix` splits the weight
  -- `kp + kc` into `kp` and `kc`, and the duality matrix `J` of `exists_isDualIsometry`
  -- identifies the factor `kc`, up to a power of the determinant, with the factor `km` composed
  -- with `g ↦ g⁻¹ᵀ`.
  let kc : Φ → ℕ → ℕ := fun τ i ↦ km τ (card n - i)
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (WeylIndex n km) (WeylIndex n kc) ℤ,
      IsDualIsometry (rowEquivFin fun _ : Φ ↦ n) J :=
    exists_isDualIsometry _ fun _ _ _ ↦ rfl
  obtain ⟨J', -, h_J'_mul_J⟩ := hJ.exists_inv
  obtain ⟨P, h_P_mul_C⟩ : HasLeftInv (comulMatrix ℤ (fun _ : Φ ↦ n) kp kc) := hasLeftInv_comulMatrix
  -- The witness over a ring `R`; `mulLinearMap R A B` is the matrix product `A * B`.
  let K (R : Type) [CommRing R] :
      Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n (kp + kc)) R :=
    mulLinearMap R (kronecker (diagonal 1) (J.map (↑))) (comulMatrix R (fun _ : Φ ↦ n) kp kc)
  -- The entries of `comulMatrix R` and of `J.map` are casts of integers, so `K R` is the cast of
  -- `K ℤ`.
  have hK_map (R : Type) [CommRing R] : (K ℤ).map ((↑) : ℤ → R) = K R := by
    aesop (add simp mul_apply) (add simp Matrix.one_apply)
  have h_cast : (Int.cast : ℤ → ℤ) = fun x : ℤ ↦ x := funext fun _ ↦ Int.cast_id
  suffices h_emb : MixedCartanEmbedding n kp km (kp + kc) from ⟨h_emb⟩
  exact
    { matrix := K ℤ
      -- `J' * J = 1` and `P * comulMatrix = 1`.
      hasLeftInv := ⟨mulLinearMap ℤ P (1 ⊗ₖ J'), by
        simp [K, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, h_cast, h_J'_mul_J, h_P_mul_C,
          Matrix.mul_assoc]⟩
      gram_eq := by
        -- `J` is an isometry, and so is `comulMatrix`.
        refine .trans ?_ comulMatrix_isometry
        simp [K, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, ← kroneckerMap_transpose, h_cast,
          ← hJ.gram_eq, Matrix.mul_assoc]
      top R _ _ := by
        -- `comulMatrix` splits the evaluation vector, and `J` reverses the second factor.
        rw [hK_map R]
        simp [K, weylEvalAt, comulMatrix_mulVec_weylEval, ← mulVec_mulVec (weylEval _ _ _),
          hJ.mulVec_weylEval R, kronecker_mulVec_vec, mul_vecMulVec]
      intertwines {R} _ _ g v := by
        -- The equivariance of `J` up to the power of the determinant, then that of `comulMatrix`.
        have hJ_law : schur km (fun τ : Φ ↦ (g τ).val⁻¹ᵀ) * J.map (Int.cast : ℤ → R) =
            (∏ τ : Φ, (g τ).det ^ ∑ i ∈ Ico 1 (card n), (km τ i : ℤ))⁻¹ •
              (J.map (Int.cast : ℤ → R) * schur kc fun τ : Φ ↦ (g τ).val) := by
          simpa [weylRep] using hJ.equivariant g
        rw [hK_map R]
        simp [hJ_law, K, weylRep, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul,
          ← comulMatrix_equivariant, kronecker_smul, Matrix.mul_assoc] }

/-- A chosen embedding with the properties `New.GL.MixedCartanEmbedding`, from the lattice of the
weight `New.mixedWeight n kp km`, with `kp τ i + km τ (card n - i)` columns of height `i`, into the
tensor product of the lattices of weights `kp` and `km`. -/
noncomputable def mixedCartan : MixedCartanEmbedding n kp km (mixedWeight n kp km) :=
  (nonempty_mixedCartanEmbedding n kp km).some

end MixedCartan

end New

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

/-!
## The invariant integral pairing of opposite weights

`New.IsHCParam κ e l` says that `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`.
`New.ofAlgForm` passes from vector-valued algebraic forms to functions on the adelic group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.CanonicalTheta
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Independence of the theta functional of the chosen group element; transport and sums

The theta functional `New.Space.θ` of a space `V` is defined by transporting a theta functional of
the standard space `New.signedSpace E s` along a chosen group element. Such a functional exists by
`New.exists_isThetaFunctional_signedSpace`.

* `New.CoordChange.exists_theta_omega_map`: a vacuum-preserving change of coordinates
  (`New.CoordChange`) that respects rational vectors transports theta functionals, up to a factor of
  modulus one.
* `New.Space.exists_mapsTo_ratVectors`: a group element that matches the rational vectors of two
  spaces exists, by Landherr's theorem.
* `New.Space.theta_omega_eq_of_mapsTo_ratVectors`: `θ` does not depend on the chosen element, since
  two choices differ by a rational point.
* `New.Space.theta_omega_rho_vacElem_eq_prod_lineTheta`: with any element that matches the rational
  vectors, `θ ∘ ω(g)` of the translates of the vacuum is a product of the rank one theta functions
  `New.lineTheta`.
* `New.Space.theta_move`: moving the point of `V` by `γ` changes `θ` to `θ ∘ ω(γ)`.
* `New.Space.theta_boxProd`: `θ` is multiplicative on orthogonal sums.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.signedSpace`: the standard space with matrix diag(s), a sum of lines.
* `New.Space.IsThetaFunctional`: A theta functional of V: a bounded θ on
  `Model (adelicHeisenberg E s)`, invariant under the rational Heisenberg operators, with
  |θ(ρ(x)vac)|² of mean 1 over 𝔸^n modulo rational points.
* `New.Space.boxProd`: For a splitting of the coordinates, the product 𝒮(V₁) × 𝒮(V₂) → 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New.Space

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.G

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {σ : ℂ →+* ℂ} [RingHomIsometric σ] (D : CoordChange E σ s₁ s) {W V : Space E n s}
  (V₁ : Space E n₁ s₁)

/-- Let `σ` be an isometric ring endomorphism of ℂ that is an involution. Let `D` be a change of
adelic coordinates `D.φ` from 𝔸^n to 𝔸^{n₁} that keeps the Heisenberg bicharacter up to `σ`, with
induced map `D.map : 𝒮 V₁ → 𝒮 V`, and let `g : G E s` be such that `g • x` is a rational vector of
`V` whenever `D.φ x` is a rational vector of `V₁`. Then there is `c : ℂ` with `‖c‖ = 1` such that
`V₁.θ f = c * σ (V.θ (V.ω g (D.map f)))` for all `f : 𝒮 V₁`. -/
lemma _root_.GRHReadable.New.CoordChange.exists_theta_omega_map [RingHomInvPair σ σ] (V : Space E n s)
    (g : G E s) (hΓ : ∀ x : n → 𝔸 E, D.φ x ∈ V₁.ratVectors → g • x ∈ V.ratVectors) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : 𝒮 V₁, V₁.θ f = c * σ (V.θ (V.ω g (D.map f))) := by
  -- f ↦ ω(g) (D.map f) intertwines the Heisenberg operators along g φ⁻¹ and keeps the norm of the
  -- vacuum, so f ↦ σ θ_V(ω(g) (D.map f)) is a theta functional of V₁ (`IsThetaFunctional.comp`).
  have h_heis (x : n₁ → 𝔸 E) (f : 𝒮 V₁) :
      V.ω g (D.map (V₁.ϱ x f)) = V.ϱ (g.adeleMatrix *ᵥ D.φ.symm x) (V.ω g (D.map f)) := by
    rw [← omega_rho, ← D.map_rho, D.φ.apply_symm_apply]
  have h_norm : V.dataInner (V.ω g (D.map V₁.vacElem)) (V.ω g (D.map V₁.vacElem)) = 1 := by
    rw [D.map_vacElem, dataInner_omega, dataInner_vacElem_vacElem]
  have h_rat (x : n₁ → 𝔸 E) (hx : x ∈ V₁.ratVectors) : g • D.φ.symm x ∈ V.ratVectors :=
    hΓ (D.φ.symm x) (by rwa [D.φ.apply_symm_apply])
  -- the functional `f ↦ σ (θ_V (ω(g) (D.map f)))`
  let F : Heisenberg.IsVacuum.Model (adelicHeisenberg E s₁) →L[ℂ] ℂ :=
    σ.toSemilinearMap.mkContinuous 1 (by simp) ∘SL V.rawTheta ∘SL (V.ω g ∘SL D.map (V₁ := V₁))
  have : ContinuousConstSMul (G E s) (n → 𝔸 E) := ContinuousSMul.continuousConstSMul
  obtain ⟨h_inv, h_mean⟩ : V₁.IsThetaFunctional F :=
    V.isThetaFunctional_rawTheta.comp V (V.ω g ∘SL D.map (V₁ := V₁))
      (D.φ.symm.trans (.mk' (.smul g) (mulVec_add _))) h_rat h_heis h_norm
  -- Invariant functionals are proportional, so θ_{V₁} is a multiple of it; both have mean 1,
  -- which gives c c̄ = 1.
  obtain ⟨h_inv₁, h_mean₁⟩ := V₁.isThetaFunctional_rawTheta
  obtain ⟨c, hc⟩ := IsThetaFunctional.eq_smul ⟨h_inv, h_mean⟩ h_inv₁
  have h_sq : c * starRingEnd ℂ c = 1 := by
    -- each term of the mean of `θ_{V₁}` is `c c̄` times the term of the mean of `F`
    simpa only [hc, _root_.smul_apply, smul_eq_mul, map_mul, mul_mul_mul_comm c,
      quotMean_const_mul, h_mean, mul_one] using h_mean₁
  have h_sq_real : ‖c‖ ^ 2 = 1 := by exact_mod_cast (Complex.mul_conj' c).symm.trans h_sq
  simp only [theta_eq_rawTheta]
  exact ⟨c, (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp h_sq_real,
    fun f ↦ DFunLike.congr_fun hc f⟩

end New.Space
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.FiniteAction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} [WeilData E] {S : Space E n s}
  {T : Space E n' s'} {a b : AutChar E}

/-! ### The action on named data -/

/-- Let `A` be a set of finite places disjoint from its conjugate, `Φ` a Schwartz–Bruhat function of
finite adelic vectors above `A`, and Φ⊗ = `schrodingerOp A Φ` the operator on `𝒮 S` that is the
combination of Heisenberg operators whose coefficients have `schrodingerCombination` equal to Φ. If
`g` is an adelic unitary whose finite part `g_f` lies in GL_n(O_w) at every w ∈ A, then `ω g` sends
Φ⊗ f to (Φ ∘ g_f⁻¹)⊗ (ω g f) for every f. -/
lemma Space.omega_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ}
    [IsSchwartzBruhat A Φ] {g : G E s} (hg : ∀ w ∈ A, g.2.atPlace w ∈ localIntGL n w) (f : 𝒮 S) :
    S.ω g (S.schrodingerOp A Φ f) = S.schrodingerOp A (fun x : n → 𝔸f E ↦ Φ (↑g.2⁻¹ *ᵥ x))
      (S.ω g f) := by
  classical
  -- By `omega_schrodingerOp` the datum moves by `g` and the vector becomes `ω g` of the name of the
  -- moved box function. As `g` is integral on `A`, it preserves the box and commutes with
  -- `projOn A`.
  have h_box : (fun x : n → 𝔸f E ↦ boxIndicator n A (g.2 *ᵥ x)) = boxIndicator n A :=
    funext fun x ↦ by simp [mulVec_mem_integralBox g.2 hg]
  rw [(omega_schrodingerOp hA S g f).2, h_box, schrodingerOp_boxIndicator hA, omega_projOn S hg,
    schrodingerOp_projOn]

/-- Let `A` be disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `A`. For an integral pair
`(g, h)` (finite parts in `stdLevel`), `pairWeil` sends `schrodingerOp A Ψ f`, the vector named by
`Ψ` on `f`, to the vector named by `x ↦ Ψ (h⁻¹ x g)` on the image of `f` under `pairWeil`. -/
lemma pairWeil_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : G E s} {h : G E s'} (hg : g.2 ∈ stdLevel E n)
    (hh : h.2 ∈ stdLevel E n') (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec ((↑h.2⁻¹ : Matrix n' n' (𝔸f E)) * vecToMatrix x *
            (g.2 : Matrix n n (𝔸f E)))))
        (pairWeil S T a b (g, h) f) := by
  rw [pairWeil_apply, pairWeil_apply, map_smul,
    omega_schrodingerOp_of_mem hA fun w _ ↦ onHom_atPlace_mem (mem_stdLevel_iff.1 hg w)
      (mem_stdLevel_iff.1 hh w)]
  simp only [onHom_snd_inv_mulVec]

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
-- module Solutions.GRHReadable.New.Reduction.Lattices.TwistedLattice
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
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

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

end PrimePadicIso

end New

end
end GRHReadable
end


