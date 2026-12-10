-- Prove2me | Definitions.hex_15.hex_35.Def_GRHReadableT053
-- name    : GRHReadableT053
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:21:00.153856+00:00
-- url     : https://prove2.me/theorems/153513de-5e2d-5d61-9b19-a85b8127b109
-- title:
--   Definitions bundle GRHReadableT053 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 69 declarations of that development: 11 definitions, 2 inductive types or structures, 6 instances and 50 theorems. The definitions and types are `GRHReadable.New.Exchange.IntegralFrame.BlockRelations`, `GRHReadable.New.Filling.imSkewLattice`, `GRHReadable.New.Filling.ratIntegralOff`, `GRHReadable.New.Period.HasJumps`, `GRHReadable.New.Period.IsHodgeFrame`, `GRHReadable.New.Period.IsHodgeTateFrame`, `GRHReadable.New.Period.asSemilinear`, `GRHReadable.New.Period.evalOnBasis`, `GRHReadable.New.Period.hodgeMatrix`, `GRHReadable.New.Period.hodgeTateMaps.pull`, `GRHReadable.New.Variety.ResiduePlace.valueMap`, `GRHReadable.New.integralOff`, `GRHReadable.New.ratToPlaces`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.LocalFactors`, `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Cohomology.ProperBaseChange.PlaceSpace`, `Lib.Cohomology.ProperBaseChange.SubringSplitting`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.General.Geometry.GaloisCovers`, `Lib.General.LinearAlgebra.PolarDecomposition`, `Lib.General.NumberTheory.CoefficientRings`, `Lib.General.NumberTheory.LatticeCovolumes`, `Lib.LocalGL.Iwahori.ParahoricStructure`, `Lib.PadicComparison.ToricTower`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.Crystalline.FixedRatios`, `Lib.PadicHodge.Crystalline.HodgeTateForms`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.Weil.Construction.AdelicRepresentation`, `Lib.Weil.Fock.WeightedNorms`, `Lib.Weil.MixedModel.FockSections`, `Lib.Weil.TameGaussSum`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT033`, `GRHReadableT034`, `GRHReadableT035`, `GRHReadableT036`, `GRHReadableT037`, `GRHReadableT038` and `GRHReadableT039` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT067`, `GRHReadableT068`, `GRHReadableT069`, `GRHReadableT071` and `GRHReadableT075`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_ad.hex_90.Def_GRHReadableT033
import Definitions.hex_98.hex_7a.Def_GRHReadableT034
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_8a.hex_df.Def_GRHReadableT036
import Definitions.hex_cf.hex_28.Def_GRHReadableT037
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_a0.hex_10.Def_GRHReadableT039

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.LocalFactors
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `f γ : Y → X` be a family of maps with left inverses `g γ`, both jointly continuous in the
parameter `γ` and the point. If `φ` is locally constant, compactly supported and zero outside `s`,
then the function `y ↦ φ (f γ y)` depends on `γ` in a locally constant way. -/
lemma schwartzBruhat.isLocallyConstant_curry (hφ : φ ∈ schwartzBruhat s) (f : Γ → Y → X)
    (g : Γ → X → Y) (hgf : ∀ (γ : Γ) (y : Y), g γ (f γ y) = y)
    (hf : Continuous ↿f := by fun_prop) (hg : Continuous ↿g := by fun_prop) :
    IsLocallyConstant fun (γ : Γ) (y : Y) ↦ φ (f γ y) := by
  -- The family `x ↦ φ (f a (g b x))` is locally constant in `(a, b, x)`. On the compact support of
  -- `φ` its members therefore all agree for `a` and `b` in an open set `U ∋ k`.
  obtain ⟨h_const, h_compact, -⟩ := hφ
  refine (IsLocallyConstant.iff_exists_open _).2 fun k ↦ ?_
  let ψ (ab : Γ × Γ) (x : X) : ℂ := φ (f ab.1 (g ab.2 x))
  have hψ : IsLocallyConstant ψ.uncurry := h_const.comp_continuous (by fun_prop)
  obtain ⟨U, hU_open, hk, hU⟩ : ∃ U : Set Γ, IsOpen U ∧ k ∈ U ∧
      U ×ˢ U ⊆ {ab : Γ × Γ | ∀ x ∈ tsupport φ, ψ ab x = ψ (k, k) x} :=
    exists_nhds_square (eventually_eqOn_of_isLocallyConstant_uncurry hψ h_compact (k, k))
  -- If `φ (f b y) ≠ 0`, compare `(a, b)` with `(b, b)` at the point `x = f b y` of the support.
  have eq_of_ne_zero {a b : Γ} (ha : a ∈ U) (hb : b ∈ U) {y : Y} (hy : φ (f b y) ≠ 0) :
      φ (f a y) = φ (f b y) := by
    have hx : f b y ∈ tsupport φ := subset_tsupport φ hy
    calc
      φ (f a y) = ψ (a, b) (f b y) := by simp only [ψ, hgf]
      _ = ψ (k, k) (f b y) := hU ⟨ha, hb⟩ _ hx
      _ = ψ (b, b) (f b y) := (hU ⟨hb, hb⟩ _ hx).symm
      _ = φ (f b y) := by simp only [ψ, hgf]
  refine ⟨U, hU_open, hk, fun a ha ↦ funext fun y ↦ ?_⟩
  -- Both values are zero, or one is not and `eq_of_ne_zero` makes them equal.
  by_cases hk_zero : φ (f k y) = 0
  · by_cases ha_zero : φ (f a y) = 0
    · simp [hk_zero, ha_zero]
    · exact (eq_of_ne_zero hk ha ha_zero).symm
  · exact eq_of_ne_zero ha hk hk_zero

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PolarDecomposition
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one

This file collects four topics of linear algebra. The first is a Gram–Schmidt process
whose change of basis is block triangular for a weight on the columns. The second concerns tight
frames of `ℂ^Φ` made of vectors of the lattice `𝔞₀` attached to a CM field. The third is the polar
decomposition in the unitary group of a diagonal sign form, with properties of accretive matrices.
The last gives a condition under which a Hermitian form takes the value `1` on a subspace.

## Main definitions and results

* `New.exists_orthonormal_mul`: the columns of a complex matrix with a left inverse
  (`New.HasLeftInv`) become orthonormal after right multiplication by an invertible matrix `b` that
  is block triangular for a given weight `wt` on the columns: `b i j = 0` whenever `wt j < wt i`.
* `New.IsTightFrame`: vectors of `𝔞₀`, with multiplicities, that form a tight frame of `ℂ^Φ`.
* `New.exists_polar`: `g = k * z` with `k` unitary and `z` positive definite and an exponential.
* `New.isAccretive_blockDiagPart_inv_mul`: the block diagonal part of `g` is invertible and
  `(blockDiagPart ε g)⁻¹ * g` is accretive.
* `New.exists_mem_dotProduct_mulVec_eq_one`: a Hermitian form on `ℂ^m` that is not negative
  semidefinite on a subspace takes the value `1` on that subspace.

Notions from other files:
* `New.signMatrix ε`: the diagonal matrix of the signs `ε`; `New.USign ε` is its unitary group, the
  invertible complex matrices `g` with `gᴴ * signMatrix ε * g = signMatrix ε`.
* `New.unitaryLie J`: the Lie algebra of this group for `J = signMatrix ε`: the real vector space
  of complex matrices `X` with `Xᴴ * J + J * X = 0`; `New.expU X` is `exp X` in the group.
* `Matrix.IsAccretive z`: the matrix `z + zᴴ` is positive definite.
* `New.WeilData E`: data on a CM field `E`; only its finite idele `α` is used here.
-/

/-! ## Gram–Schmidt with a block triangular change of basis -/

/-!
## Tight frames in the lattice 𝔞₀

For a CM field `E` with CM type `Φ` (`New.CMType`) and the finite idele `α` of `New.WeilData`,
`𝔞₀ = E ∩ α Ô` is a lattice in `ℂ^Φ`; `New.Ô` is the ring of integral finite adeles.
-/

/-! ## Polar decomposition in U(p,q) and accretive matrices -/

/-! ## Hermitian forms that represent one -/

section HermitianRepresentsOne

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder

/-- If the form `v ↦ star v ⬝ᵥ β *ᵥ v` of a Hermitian matrix `β` is not negative semidefinite on a
subspace `S`, then it takes the value `1` on `S`. -/
lemma New.exists_mem_dotProduct_mulVec_eq_one {m : Type*} [Fintype m] {β : Matrix m m ℂ}
    (hβ : β.IsHermitian) (S : Submodule ℂ (m → ℂ)) (hS : ¬∀ v ∈ S, star v ⬝ᵥ β *ᵥ v ≤ 0) :
    ∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1 := by
  -- Some `v` has a real, positive value `c`; rescale it by `(√c)⁻¹`.
  obtain ⟨v, hv, h_not_le⟩ := not_forall₂.1 hS
  have h_real : (star v ⬝ᵥ β *ᵥ v).im = 0 := hβ.im_star_dotProduct_mulVec_self v
  have h_pos : 0 < (star v ⬝ᵥ β *ᵥ v).re := by simpa [Complex.le_def, h_real] using h_not_le
  set c : ℝ := (star v ⬝ᵥ β *ᵥ v).re with hc
  have h_scale : (√c)⁻¹ * ((√c)⁻¹ * c) = 1 := by simp [field, Real.sq_sqrt h_pos.le]
  exact ⟨((√c)⁻¹ : ℂ) • v, S.smul_mem _ hv, by
    simp [Complex.ext_iff, h_real, mulVec_smul, ← hc, h_scale]⟩

end HermitianRepresentsOne
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Let `J''` be the block diagonal sum of `J` and `J'`, and let `g` be in `U J''`. If `J'` is
invertible, `g` is `diag(a, 1)` with `a` in `U J` if and only if its second block of columns is
that of the identity matrix (`U.mem_range_sum_left`). If `J` is invertible, `g` is `diag(1, a)`
with `a` in `U J'` if and only if its first block of columns is that of the identity matrix
(`U.mem_range_sum_right`). -/
lemma U.exists_sum_eq_iff_toCols_eq {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R}
    {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'') {g : U J''} :
    (IsUnit J' → ((∃ a : U J, sum h (a, 1) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₂ = fromRows 0 1)) ∧
    (IsUnit J → ((∃ a : U J', sum h (1, a) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₁ = fromRows 1 0)) :=
  ⟨mem_range_sum_left h, mem_range_sum_right h⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-- The ring of finite adeles of `E` that are integral at every place outside `S`. -/
def integralOff : Subring (𝔸f E) := ⨅ w ∉ S, (LocInt w).toSubring.comap (evalAt w)

/-- The diagonal ring homomorphism from `E` to the product of the completions `E_w`, `w ∈ S`. -/
abbrev ratToPlaces : E →+* LocProd S := (evalPlaces S).comp (algebraMap E (𝔸f E))

/-- The ring of `S`-integers of `E`: the elements integral at every finite place outside `S`. -/
abbrev Filling.ratIntegralOff : Subring E := (integralOff S).comap (algebraMap E (𝔸f E))

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-! ### The involution -/

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.PlaceSpace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The space of places of residue fields and its properness over the base

Spaces are functors from rings to sets (`New.Variety.PointFunctor`). For `s : Z ⟶ reprBy D` and a
point `x ∈ Z(C)`, the ring map under `x` is `baseRingMap s x : D ⟶ C`. The space of places is a form
of the Riemann–Zariski space. It is used to cover a proper functor `Z` over `D`.

A place of a `D`-algebra `P` is a prime `q` of `P` together with a valuation ring of `κ(q)` over
`D`. For `α : D ⟶ P`, the ring `T = prodValuationRing α` is the product of these valuation rings.
Each `t ∈ P` is a ratio `a t / b t` in it, with `a = numerator` and `b = denominator`. The space of
places `W` of a valuative lift `z`, with `z.point ∈ Z(T)`, has as points over `C` the classes of
maps `f : T → C`. Two maps are identified if they give the same point `Z.map f z.point` of `Z(C)`
and the same ratios `(f (a t) : f (b t))`.

* `New.Variety.IsProperOver`: properness, as a closed diagonal and a valuative criterion.
* `New.Variety.ResiduePlace.placeSpace`: the space of places `W`.
* `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a point of `W` in a local ring comes
  from one place.
* `New.Variety.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `D`.

Notions from other files:
* `New.Variety.reprBy D`: the functor `Hom(D, −)` represented by `D`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

noncomputable section

open _root_.Pi _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField _root_.GRHReadable.Set _root_.Set _root_.algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

namespace ResiduePlace

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

/-! ### The space of places and its loci -/

variable {z} {R : Type} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal]
  (x : placeSpace z C)

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

/-! ### Points in local rings, and properness -/

/-- Let `q` be a maximal ideal of `P` and `x` a point of the space of places in a local ring `R`
that kills `q`. There are a valuation ring `V` of `κ(q)` over `D` and a map `φ : V → R` such that
`V` is the subring of `κ(q)` on which `x` is finite, and `x` is the class of
`prodValuationRing → O ⊆ V → R` for every valuation ring `O ⊆ V` over `D`. -/
lemma exists_valuationSubring_eq_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) :
    ∃ (V : ValuationSubring q.ResidueField) (_ : ∀ d : D, ↑(baseRingMap s ξ d) ∈ V) (φ : V →+* R),
      finiteValueSubring z ⟨x, hq⟩ = V.toSubring ∧
      ∀ (O : ValuationSubring q.ResidueField) (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O)
        (h_le : O ≤ V),
        x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ ofHom (φ.comp (O.inclusion V h_le))⟧⟩ := by
  obtain ⟨⟨⟨q', hq'⟩, V, hV⟩, φ, φ_local : IsLocalHom φ, hx⟩ := exists_isLocalHom_eq_projHom_comp x
  have h_kill : x ∈ (killingPlaces z q').obj (of R) := by
    simpa [hx V hV le_rfl] using projHom_mem_killingPlaces ⟨⟨q', hq'⟩, V, hV⟩ _
  -- The place lies over `q`: for `t ∈ q` with `y * t * t = t`, either `t ∈ q'` or `1 - y * t ∈ q'`.
  -- In the second case `x` kills `y * t` and `1 - y * t`, so `1` would have the value `0`.
  have h_le : q ≤ q' := by
    intro t ht
    obtain ⟨y, hy : y * t * t = t⟩ := z.absolutely_flat t
    have h_prod : (1 - y * t) * t ∈ q' := by simp [sub_mul, hy]
    refine (hq'.mem_or_mem h_prod).resolve_left fun hmem ↦ ?_
    have h_one : ((1 : P), (0 : R)) ∈ placeGraph x := by
      simpa using add_mem (hq _ (q.mul_mem_left y ht)) (h_kill _ hmem)
    exact one_ne_zero (placeGraph_unique (one_mem _) h_one)
  -- `q'` is `q`, as `q` is maximal, and `x` is the class of `projHom ≫ φ`
  obtain rfl : q = q' := M.eq_of_le hq'.ne_top h_le
  obtain rfl := hx V hV le_rfl
  -- the ring where the place is finite is the valuation ring `V`
  refine ⟨V, hV, φ, Subring.ext (q.algebraMap_residueField_surjective.forall.mpr fun t ↦ ?_), hx⟩
  rw [mem_finiteValueSubring_iff]
  by_cases ht : algebraMap P _ t ∈ V
  · simp [denominator, ht]
  · -- `φ` is local, and `t⁻¹` is not a unit of `V` when `t ∉ V`
    have h_nonunit (h_inv : (algebraMap P _ t)⁻¹ ∈ V) : ¬IsUnit (⟨_, h_inv⟩ : V) := by
      simp [Submonoid.isUnit_iff_and, ht]
    simp [denominator, ht]
    exact h_nonunit _

/-- Let `x` be a point of the space of places in a local ring that kills the maximal ideal `q`. The
subring of `κ(q)` on which `x` is finite is a valuation ring. -/
lemma finiteValueSubring_mem_or_inv_mem {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (t : q.ResidueField) :
    t ∈ finiteValueSubring z ⟨x, hq⟩ ∨ t⁻¹ ∈ finiteValueSubring z ⟨x, hq⟩ := by
  obtain ⟨V, -, -, h_eq, -⟩ := exists_valuationSubring_eq_finiteValueSubring hq
  simpa [h_eq] using V.mem_or_inv_mem t

/-- Let `x` be a point of the space of places in a local ring `R` that kills the maximal ideal `q`,
and `O` a valuation ring of `κ(q)` over `D` inside the subring on which `x` is finite. Then `x` is
the class of `prodValuationRing → O → R` for some map `O → R`. -/
lemma exists_eq_projHom_comp_of_le_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (O : ValuationSubring q.ResidueField)
    (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O.toSubring ≤ finiteValueSubring z ⟨x, hq⟩) :
    ∃ φ : of O ⟶ ⟨R⟩, x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ φ⟧⟩ := by
  obtain ⟨V, -, φ, h_eq, hx⟩ := exists_valuationSubring_eq_finiteValueSubring hq
  exact ⟨_, hx O hO (h_le.trans_eq h_eq)⟩

end ResiduePlace

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.SubringSplitting
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting absolutely integrally closed subrings with a Mayer–Vietoris sequence

This file gives a splitting step in an induction over the absolutely integrally closed subrings of
an algebraically closed field `K` that contain the image of `γ : D →+* K`. A subring `B` of this
kind that is not a valuation ring is replaced by the integral closures of `B[t]` and `B[1 / t]`,
as in the cover of a projective line by two charts. These two larger rings fit into a short exact
Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on the spectra modulo `J`.

## Main definitions and results

* `New.Variety.absIntegrallyClosedSubrings`: the absolutely integrally closed subrings of `K`
  containing the image of `γ`.
* `New.Variety.absIntegrallyClosedSubrings.quotientFunctor`: the functor `B ↦ B / J B` on these
  subrings.
* `New.Variety.absIntegrallyClosedSubrings.exists_isSplitting_isMayerVietorisExact`: the two larger
  rings and a short exact Mayer–Vietoris sequence of locally constant `ZMod ℓ`-valued functions on
  the spectra modulo `J`.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.
* `New.ThePrime`: `ThePrime ℓ` fixes the prime `ℓ` (it extends `Fact ℓ.Prime`).
* `New.Variety.locConstSpec`: For an abelian group Λ, the functor on commutative rings sending A to
  the group of locally constant functions Spec A → Λ; it sends a ring map to pull-back along the map
  of spectra.
* `New.Variety.IsLineChartCase` (in `Lib.Cohomology.ProperBaseChange.LineCharts`): the condition on
  the chart `R[1 / a]` of a line modulo an ideal `I` of `R`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

section SubringSplitting

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.Subring _root_.Subring _root_.Ideal.Quotient _root_.IsLocalization _root_.IsLocalization.Away _root_.PrimeSpectrum _root_.Fact _root_.LocallyConstant _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.LocalSubring

variable {ℓ : ℕ} {K : Type} [ThePrime ℓ] [Field K] {S T U : Subring K}
  [h : Fact (S ≤ T)] {D : CommRingCat} (J : Ideal D) (γ : D →+* K)

attribute [local instance] GRHReadable.New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed
/-- Let `S` be an absolutely integrally closed subring of `K`, and `t ∈ K` with `b * (1 - t) = 1`
for some `b ∈ S`. Then the integral closure of `S[t]` is the localisation of `S` away from `b`; it
is an `S`-algebra through the inclusion. -/
lemma IsAbsIntegrallyClosed.isLocalization_away_integralClosureAdjoin [IsAlgClosed K]
    {S : Subring K}
    (hS : IsAbsIntegrallyClosed S) {t : K} [h : Fact (S ≤ integralClosureAdjoin S t)] (b : S)
    (hb : b * (1 - t) = 1) : IsLocalization.Away b (integralClosureAdjoin S t) := by
  refine hS.isLocalization_away b (sub_mem (one_mem _) (mem_integralClosureAdjoin S t)) hb
    fun {U} _ hU h_mem ↦ integralClosureAdjoin_le_iff.mpr ⟨hU, ?_⟩
  -- `t = 1 - (1 - t)` lies in `U`.
  simpa using sub_mem (one_mem U) h_mem

section Splitting

attribute [local instance] GRHReadable.New.Variety.instIsIntegrallyClosedInSubtypeMemSubringOfIsAbsIntegrallyClosed
variable {γ} {B B₁ B₂ B₃ : absIntegrallyClosedSubrings γ}

/-- Let `t ∈ K` with `t ∉ B` and `t⁻¹ ∉ B`. Let `B₁`, `B₂` be the integral closures of `B[t]` and
`B[t⁻¹]`, and `B₃` the subring that they generate. Then `B` splits into `B₁` and `B₂`, generating
`B₃`. -/
lemma absIntegrallyClosedSubrings.isSplitting_of_integralClosureAdjoin [IsAlgClosed K]
    {t : K} (ht : t ∉ B.val) (ht_inv : t⁻¹ ∉ B.val) (hB₁ : B₁.val = integralClosureAdjoin B.val t)
    (hB₂ : B₂.val = integralClosureAdjoin B.val t⁻¹) (hB₃ : B₃.val = B₁.val ⊔ B₂.val) :
    IsSplitting B B₁ B₂ B₃ := by
  have lt_of_notMem {s : K} {B' : absIntegrallyClosedSubrings γ} (hs : s ∉ B.val)
      (hB' : B'.val = integralClosureAdjoin B.val s) : B < B' := by
    rw [← Subtype.coe_lt_coe, hB', SetLike.lt_iff_le_and_exists]
    exact ⟨le_integralClosureAdjoin B.val s, s, mem_integralClosureAdjoin B.val s, hs⟩
  refine ⟨lt_of_notMem ht hB₁, lt_of_notMem ht_inv hB₂, hB₃, fun V hV ↦ ?_⟩
  -- A valuation ring of `K` contains `t` or `t⁻¹`, and it is integrally closed in `K`.
  have hV_aic : IsAbsIntegrallyClosed V.toSubring :=
    (inferInstance : IsAbsIntegrallyClosedLocal V).toIsAbsIntegrallyClosed
  rw [hB₁, hB₂, integralClosureAdjoin_le_iff, integralClosureAdjoin_le_iff]
  exact (V.mem_or_inv_mem t).imp (And.intro hV) (And.intro hV)

end Splitting

end New.Variety

end SubringSplitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ResiduePlace end GRHReadable.New.Variety.ResiduePlace
namespace GRHReadable.New.Variety.absIntegrallyClosedSubrings end GRHReadable.New.Variety.absIntegrallyClosedSubrings
namespace GRHReadable.Subring end GRHReadable.Subring
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

section ProperBaseChange2

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ResiduePlace _root_.GRHReadable.New.Variety.absIntegrallyClosedSubrings _root_.Filter _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.Subring _root_.Subring _root_.RingHom

section ValueMap

variable {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D} {ξ : Y.obj P}
  {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal] {J : Ideal D}

/-- For a place `x` that is finite on `B` and kills `J`, the restriction of `residueValue x` to `B`
kills the ideal `J B`. -/
lemma New.Variety.ResiduePlace.extendedIdeal_le_ker_residueValue_comp
    {B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)}
    {C : CommRingCat} (x : (placesFiniteOn z J B.val).toFunctor.obj C) :
    extendedIdeal J ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom) B ≤
      RingHom.ker ((residueValue x.val).comp (B.val.inclusion x.prop.right)) :=
  map_le_of_le_comap (K := ker _) fun a ha ↦
    (residueValue_apply (baseRingMap_mem_placeGraph a)).trans (x.prop.left a ha)

/-- The value map. Let `s : Y → h_D`, let `z` be a valuative lift of `ξ ∈ Y(P)`, let `q` be a
maximal ideal of `P`, `J` an ideal of `D`, and `B` a ring in `absIntegrallyClosedSubrings` for the
map from `D` to the residue field at `q`. A place `x` with values in `C` that is finite on `B` and
kills `J` gives a ring map `B / J B → C`, naturally in `C`, which sends the class of the residue
of `t` to the value of `x` at `t` (`ResiduePlace.baseRingMap_valueMap_mk`). -/
def New.Variety.ResiduePlace.valueMap {Y : PointFunctor} {D P : CommRingCat} {s : Y ⟶ reprBy D}
    {ξ : Y.obj P} {q : Ideal P} [q.IsMaximal] (z : ValuativeLift s ξ) (J : Ideal D)
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom)) :
    (placesFiniteOn z J B.val).toFunctor ⟶ reprBy ((quotientFunctor J _).obj B) where
  app C := ↾fun x ↦ ⟨ofHom (lift _ ((residueValue x.val).comp (B.val.inclusion x.prop.right))
    (extendedIdeal_le_ker_residueValue_comp x))⟩
  naturality C C' k := by
    -- A map of rings of values carries the graph of `x` into that of its image.
    ext x
    congrm ⟨?_⟩
    ext ⟨u, ht⟩
    obtain ⟨w, rfl⟩ := x.prop.2 ht
    -- For `w = (t, c)` it remains that `t` with the value of `residueValue x` at its residue lies
    -- in `placeGraph x`: this pair is `w`.
    have h_mem :
        (w.val.1, residueValue x.val ⟨_, ⟨w.val, w.prop⟩, rfl⟩) ∈ placeGraph x.val.val := by
      simpa only [residueValue_apply w.prop] using w.prop
    exact residueValue_apply (placeGraph_map h_mem)

/-- The value map sends the class of the residue of `t` to `c` when the place `x` gives `t` the
value `c`. -/
lemma New.Variety.ResiduePlace.baseRingMap_valueMap_mk {Y : PointFunctor} {D P : CommRingCat}
    {s : Y ⟶ reprBy D} {ξ : Y.obj P} {z : ValuativeLift s ξ} {q : Ideal P} [q.IsMaximal]
    {J : Ideal D}
    (B : absIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp (baseRingMap s ξ).hom))
    {C : CommRingCat} {x : (placesFiniteOn z J B.val).toFunctor.obj C} {t : P} {c : C}
    (ht : algebraMap P q.ResidueField t ∈ B.val) (h_graph : (t, c) ∈ placeGraph x.val.val) :
    baseRingMap (B := C) (valueMap z J B) x
      (Ideal.Quotient.mk _ ⟨algebraMap P q.ResidueField t, ht⟩) = c :=
  residueValue_apply h_graph

end ValueMap

end ProperBaseChange2

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and perfected blow-up charts,
and it shows that étale algebras lift along surjections and are perfect over a perfect base in which
p = 0. It also proves that a Laurent polynomial that is a polynomial both in T and in T⁻¹ is
constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.exists_etale_lift`: an étale algebra over a quotient of C lifts to an étale algebra
  over C.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

noncomputable section

/-! ## Constant Laurent polynomials -/

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and blow-up charts

The category `New.Variety.PerfectAlg S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

section PerfectAlgebras

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.PerfectClosure _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AlgHom _root_.Polynomial _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.Algebra.TensorProduct _root_.CategoryTheory.ObjectProperty _root_.CharP

/-! ### Perfect algebras and Frobenius -/

variable {S : Type} [CommRing S] [ThePrime p]

lemma perfectRing_of_bijective_frobPow (hp : (p : S) = 0) (h_bij : Bijective (frobPow hp 1)) :
    PerfectRing S p := ⟨by rwa [coe_frobPow_one] at h_bij⟩

open _root_.LaurentPolynomial hiding C

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

/-! ### Tensor products and blow-up charts -/

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GaloisCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.RingHom _root_.CategoryTheory.Over _root_.GRHReadable.Set _root_.Set _root_.AlgebraicGeometry.Scheme _root_.IsArtinianRing _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits.Pi _root_.CategoryTheory.Limits.pullback _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Module _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.FormallyUnramified _root_.AlgebraicGeometry.LocallyQuasiFinite _root_.AlgebraicGeometry.IsOpenImmersion _root_.IsLocalization _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure

attribute [local instance low] Fintype.ofFinite

-- `S` is the base scheme, `b` a complex point of it, and `F j a` a complex point of the factor
-- `Z j` over `b`, for `j` in the finite set `J` and `a` in the index set `A`.
variable {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J] {Z : J → Over S}
  {F : (j : J) → A → (Over.mk b ⟶ Z j)}

/-- Chase–Harrison–Rosenberg. Let `B` be a finite `A`-algebra with `A → B` injective and `G` a
finite group. Assume: (a) `σ` is a right action of `G` on `B` by `A`-algebra maps, that is
`σ 1 = id` and `σ (g * h) = σ h ∘ σ g`; (b) for every field `k` over `A` and any two `A`-algebra
maps `x y : B → k` there is exactly one `g` with `x ∘ σ g = y`; (c) every element of `B` fixed
by all `σ g` comes from `A`. Then `B` is étale over `A`. -/
lemma etale_of_simply_transitive {A : Type*} {B : Type} {G : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Group G] [Finite G]
    (h_inj : Function.Injective (algebraMap A B)) (σ : G →* (B →ₐ[A] B)ᵐᵒᵖ)
    (h_points : ∀ (k : Type) [Field k] [Algebra A k] (x y : B →ₐ[A] k),
      ∃! g : G, ∀ b : B, x ((σ g).unop b) = y b)
    (h_invariant : ∀ s : B, (∀ g : G, (σ g).unop s = s) → ∃ a : A, algebraMap A B a = s) :
    Algebra.Etale A B := by
  classical
  -- Find `x i`, `y i` in `B` with `∑ i, σ g (y i) * x i = if g = 1 then 1 else 0`. With the trace
  -- `t` they form a dual basis, so `B` is projective; and `∑ i, y i ⊗ x i` is a separability
  -- element, so `B` is unramified.
  let tr : B →ₗ[A] B := ∑ g : G, (σ g).unop.toLinearMap
  let t : B →ₗ[A] A := tr.codRestrictOfInjective (Algebra.linearMap A B) h_inj fun s ↦
    h_invariant (tr s) fun g ↦ by
      simpa [tr] using Equiv.sum_comp (.mulRight g) fun h ↦ (σ h).unop s
  have ht (s : B) : algebraMap A B (t s) = ∑ g : G, (σ g).unop s := by
    simpa [tr] using tr.codRestrictOfInjective_comp_apply (Algebra.linearMap A B) h_inj _ s
  -- The kernels of the maps `b ⊗ b' ↦ σ g b * b'` are pairwise coprime: a maximal ideal over two
  -- of them gives two points of `B` in its residue field, related by both group elements.
  let 𝔞 (g : G) : Ideal (B ⊗[A] B) := ker (productMap (σ g).unop (.id A B))
  have h_coprime : Pairwise (IsCoprime on 𝔞) := by
    refine fun g g' h_ne ↦ isCoprime_iff_sup_eq.2 (by_contra fun h_sup ↦ h_ne ?_)
    obtain ⟨𝔪, h𝔪, h_le⟩ := exists_le_maximal _ h_sup
    let : Field (B ⊗[A] B ⧸ 𝔪) := Quotient.field 𝔪
    let left : B →ₐ[A] B ⊗[A] B ⧸ 𝔪 := (mkₐ A 𝔪).comp includeLeft
    let right : B →ₐ[A] B ⊗[A] B ⧸ 𝔪 := (mkₐ A 𝔪).comp includeRight
    have h_rel (g : G) (hg : 𝔞 g ≤ 𝔪) (b : B) : right ((σ g).unop b) = left b :=
      Ideal.Quotient.eq.2 (hg (show 1 ⊗ₜ[A] (σ g).unop b - b ⊗ₜ[A] 1 ∈ 𝔞 g by simp [𝔞]))
    exact (h_points _ right left).unique (h_rel g (le_sup_left.trans h_le))
      (h_rel g' (le_sup_right.trans h_le))
  -- Chinese remainder theorem: `u = ∑ i, y i ⊗ x i` is `1` modulo `𝔞 1` and `0` modulo the others.
  obtain ⟨u, hu⟩ : ∃ u : B ⊗[A] B, ∀ g : G, u - Pi.single (M := fun _ ↦ B ⊗[A] B) 1 1 g ∈ 𝔞 g :=
    exists_forall_sub_mem_ideal h_coprime _
  obtain ⟨r, y, x, rfl⟩ := exists_sum_tmul_eq u
  have h_delta (g : G) : ∑ i, (σ g).unop (y i) * x i = if g = 1 then 1 else 0 := by
    simpa [𝔞, sub_eq_zero, single_apply, apply_ite] using hu g
  have h_dual (z : B) : ∑ i, t (z * y i) • x i = z :=
    calc ∑ i, t (z * y i) • x i
      _ = ∑ g : G, (σ g).unop z * ∑ i, (σ g).unop (y i) * x i := by
        simp [Algebra.smul_def, ht, sum_mul, mul_sum, sum_comm (s := univ (α := G)), mul_assoc]
      _ = z := by simp [h_delta]
  -- Expand both sides in the dual basis and move the scalars across `⊗`.
  have h_swap (s : B) : ∑ i, (s * y i) ⊗ₜ[A] x i = ∑ i, x i ⊗ₜ[A] (s * y i) :=
    calc ∑ j, (s * y j) ⊗ₜ[A] x j
      _ = ∑ j, (∑ i, t (s * y j * y i) • x i) ⊗ₜ[A] x j := by simp only [h_dual]
      _ = ∑ i, x i ⊗ₜ[A] ∑ j, t (s * y i * y j) • x j := by
        simp only [sum_tmul, tmul_sum, smul_tmul]
        exact sum_comm.trans (by simp only [mul_right_comm])
      _ = ∑ i, x i ⊗ₜ[A] (s * y i) := by simp only [h_dual]
  have h_unramified : FormallyUnramified A B := by
    refine iff_exists_tensorProduct.2 ⟨∑ i, y i ⊗ₜ x i, fun s ↦ ?_, by simpa using h_delta 1⟩
    have h_symm : ∑ i, y i ⊗ₜ[A] x i = ∑ i, x i ⊗ₜ[A] y i := by simpa using h_swap 1
    rw [sub_mul, sub_eq_zero]
    calc (1 : B) ⊗ₜ[A] s * ∑ i, y i ⊗ₜ[A] x i
      _ = (1 : B) ⊗ₜ[A] s * ∑ i, x i ⊗ₜ[A] y i := by rw [h_symm]
      _ = s ⊗ₜ[A] (1 : B) * ∑ i, y i ⊗ₜ[A] x i := by simp [mul_sum, h_swap]
  have h_projective : Projective A B :=
    .of_split (.pi fun i ↦ t.comp (.mulRight A (y i))) (Fintype.linearCombination A x)
      (LinearMap.ext h_dual)
  -- finite and projective, hence flat and finitely presented
  have : Module.FinitePresentation A B := finitePresentation_of_projective A B
  exact .of_formallyUnramified_of_flat

/-- Let `c : W ⟶ Z` be a Galois covering with group `Δ` acting through `s`, and `π : T ⟶ Z` a map
from a scheme whose field-valued points have characteristic zero. If `p : X ⟶ W` lies over
`r : X ⟶ T`, then two points of `X` with the same image under `r` have images under `p` in the
same `Δ`-orbit. -/
lemma IsGaloisCovering.exists_apply_eq_of_apply_eq.{u} {R : CommRingCat.{u}} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {T X : Scheme} {π : T ⟶ Z.left}
    (h_char : ∀ (K : Type u) [Field K], (Spec (of K) ⟶ T) → CharZero K)
    {p : X ⟶ W.left} (r : X ⟶ T) (hr : p ≫ c.left = r ≫ π) (w v : X) (hv : r v = r w) :
    ∃ g : Δ, (s g).asHom.left (p w) = p v := by
  -- Lift `(v, w)` to a point `t` of the fibre product and use its residue field.
  obtain ⟨t, rfl, rfl⟩ := Pullback.exists_preimage_pullback v w hv
  let j : Spec (residueField _ t) ⟶ pullback r r := fromSpecResidueField _ t
  have : CharZero (residueField _ t) := h_char _ (j ≫ fst r r ≫ r)
  have h_fibre : (j ≫ snd r r ≫ p) ≫ c.left = (j ≫ fst r r ≫ p) ≫ c.left := by
    simp [hr, condition_assoc]
  obtain ⟨g, hg, -⟩ : ∃! g : Δ, (j ≫ snd r r ≫ p) ≫ (s g).asHom.left = j ≫ fst r r ≫ p :=
    hG.torsor (residueField _ t) _ _ h_fibre
  refine ⟨g, ?_⟩
  simpa [j] using congrArg (fun y ↦ y default) hg

/-- Let `c : W ⟶ Z` be a Galois covering with group `Δ`, let `π : T ⟶ Z` be a map from a scheme
whose field-valued points have characteristic zero, and let `p : X ⟶ W`, injective on points, lie
over `r : X ⟶ T`. Then the fibres of `r` are finite. -/
lemma IsGaloisCovering.finite_preimage_singleton.{u} {R : CommRingCat.{u}} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {T X : Scheme} {π : T ⟶ Z.left}
    (h_char : ∀ (K : Type u) [Field K], (Spec (of K) ⟶ T) → CharZero K)
    {p : X ⟶ W.left} (hp : Function.Injective p) (r : X ⟶ T) (hr : p ≫ c.left = r ≫ π) (x : X) :
    (r ⁻¹' {r x}).Finite :=
  -- each fibre lies in the preimage of a `Δ`-orbit
  have h_orbit : r ⁻¹' {r x} ⊆ p ⁻¹' range fun g : Δ ↦ (s g).asHom.left (p x) :=
    hG.exists_apply_eq_of_apply_eq h_char r hr x
  ((finite_range _).preimage hp.injOn).subset h_orbit

/-- Let `Spec B` be the pull-back of `c : W ⟶ Z` along `u : Spec A ⟶ Z`, with projection `p` to
`W`. A point `y` of `W` with values in an `A`-algebra `K` that lies over the point
`Spec K ⟶ Spec A ⟶ Z` comes from an `A`-algebra map `B → K`. Here `specMap φ` is the morphism
of spectra induced by a ring map `φ`. -/
lemma exists_algHom_specMap_comp_eq {W Z : Scheme} {c : W ⟶ Z} {A B : Type} [CommRing A]
    [CommRing B] [Algebra A B] {p : Spec (of B) ⟶ W} {u : Spec (of A) ⟶ Z}
    (hp : IsPullback p (specMap (algebraMap A B)) c u) (K : Type) [CommRing K] [Algebra A K]
    (y : Spec (of K) ⟶ W) (hy : y ≫ c = specMap (algebraMap A K) ≫ u) :
    ∃ χ : B →ₐ[A] K, specMap χ ≫ p = y := by
  let l : specOver A K ⟶ specOver A B := homMk (hp.lift y _ hy) (hp.lift_snd y _ hy)
  obtain ⟨χ, hχ⟩ := specOver.map_bijective.surjective l
  have h_left : specMap (χ : B →+* K) = hp.lift y _ hy := congrArg Hom.left hχ
  exact ⟨χ, by rw [h_left, hp.lift_fst]⟩

/-- Let `c : W ⟶ Z` be a Galois covering with group `Δ` acting through `s`, and let `Spec B` be its
pull-back along `u : Spec A ⟶ Z`, where the field-valued points of `A` have characteristic zero and
the projection `p : Spec B ⟶ W` is a monomorphism. Then `Δ` acts on the `A`-algebra `B` from the
right, compatibly with `s` and simply transitively on the field-valued points of `B` over `A`.
(Galois covering: `c` is surjective and `Δ` is simply transitive on its fibres of points in fields
of characteristic zero; `specMap φ` is the morphism of spectra induced by `φ`.) -/
lemma IsGaloisCovering.exists_simply_transitive_action {R : CommRingCat} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) :
    ∃ σ : Δ →* (B →ₐ[A] B)ᵐᵒᵖ,
      (∀ g : Δ, specMap (σ g).unop ≫ p = p ≫ (s g).asHom.left) ∧
      ∀ (K : Type) [Field K] [Algebra A K] (x y : B →ₐ[A] K),
        ∃! g : Δ, ∀ b : B, x ((σ g).unop b) = y b := by
  have h_exists (g : Δ) : ∃ χ : B →ₐ[A] B, specMap χ ≫ p = p ≫ (s g).asHom.left :=
    exists_algHom_specMap_comp_eq hp B (p ≫ (s g).asHom.left)
      (by simp [← comp_left, hG.comp_eq, hp.w])
  choose act h_act using h_exists
  -- As `p` is mono, identities between points of `W` are identities between ring maps.
  have h_cancel {K : Type} [CommRing K] [Algebra A K] (x y : B →ₐ[A] K) :
      specMap (x : B →+* K) ≫ p = specMap (y : B →+* K) ≫ p ↔ x = y := by
    simp [cancel_mono, Spec.map_inj, ConcreteCategory.hom_ext_iff, AlgHom.ext_iff]
  have h_comp {K : Type} [CommRing K] [Algebra A K] (x : B →ₐ[A] K) (g : Δ) :
      specMap (x.comp (act g) : B →+* K) ≫ p = (specMap (x : B →+* K) ≫ p) ≫ (s g).asHom.left := by
    rw [Category.assoc, ← h_act, ← Spec.map_comp_assoc]
    rfl
  have h_id : specMap (RingHom.id B) = 𝟙 (Spec (of B)) := Spec.map_id _
  have h_one : act 1 = .id A B := (h_cancel _ _).1 (by simp [h_act, h_id])
  have h_mul (g h : Δ) : act (g * h) = (act h).comp (act g) :=
    (h_cancel _ _).1 (by simp [h_comp, h_act])
  let σ : Δ →* (B →ₐ[A] B)ᵐᵒᵖ :=
    { toFun g := .op (act g)
      map_one' := congrArg MulOpposite.op h_one
      map_mul' g h := congrArg MulOpposite.op (h_mul g h) }
  refine ⟨σ, h_act, fun K _ _ x y ↦ ?_⟩
  have : CharZero K := h_char K (specMap (algebraMap A K))
  have h_fibre :
      (specMap (x : B →+* K) ≫ p) ≫ c.left = (specMap (y : B →+* K) ≫ p) ≫ c.left := by
    simp [hp.w, ← Spec.map_comp_assoc, ← ofHom_comp]
  simpa [σ, ← h_comp, h_cancel, AlgHom.ext_iff] using hG.torsor K _ _ h_fibre

section ProductOfFields

-- `Ω m` is an algebra over the residue field of the reduced Artinian ring `N` at `m`.
variable {N : Type*} [CommRing N] [IsArtinianRing N] [IsReduced N] {Ω : MaximalSpectrum N → Type*}
  [∀ m, CommRing (Ω m)] [∀ m, Algebra N (Ω m)] [∀ m, Algebra (N ⧸ m.asIdeal) (Ω m)]
  [∀ m, IsScalarTower N (N ⧸ m.asIdeal) (Ω m)]

/-- A reduced Artinian ring `N` embeds in any product over its maximal ideals `m` of faithful
algebras over the residue fields `N ⧸ m`. -/
lemma algebraMap_pi_injective
    (hΩ : ∀ m : MaximalSpectrum N, Function.Injective (algebraMap (N ⧸ m.asIdeal) (Ω m))) :
    Function.Injective (algebraMap N (∀ m : MaximalSpectrum N, Ω m)) := fun x y h_eq ↦
  (equivPi N).injective <| funext fun m ↦ hΩ m <| by
    simpa [IsScalarTower.algebraMap_apply N (N ⧸ m.asIdeal) (Ω m)] using congrFun h_eq m

/-- An element of the product of the `Ω m` whose components all come from the residue fields of
the reduced Artinian ring `N` comes from `N`. -/
lemma exists_algebraMap_pi_eq {z : ∀ m : MaximalSpectrum N, Ω m}
    (hz : ∀ m : MaximalSpectrum N, z m ∈ Set.range (algebraMap (N ⧸ m.asIdeal) (Ω m))) :
    ∃ v : N, algebraMap N (∀ m : MaximalSpectrum N, Ω m) v = z := by
  choose w hw using hz
  obtain ⟨v, rfl⟩ := (equivPi N).surjective w
  exact ⟨v, funext fun m ↦ (IsScalarTower.algebraMap_apply _ _ _ _).trans (hw m)⟩

end ProductOfFields

/-- If `A` is a smooth algebra over a normal domain `P`, then `A` is integrally closed in
`A ⊗[P] Frac P`. -/
lemma exists_algebraMap_eq_of_isIntegral_of_smooth {P A : Type} [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [CommRing A] [Algebra P A] [Algebra.Smooth P A]
    {v : A ⊗[P] FractionRing P} (hv : IsIntegral A v) :
    ∃ x : A, algebraMap A (A ⊗[P] FractionRing P) x = v := by
  -- Integral closure commutes with smooth base change, and `P` is its own integral closure.
  let F : Type := FractionRing P
  have h_normal : Function.Surjective (algebraMap P (integralClosure P F)) :=
    fun z ↦ (isIntegral_iff.mp z.prop).imp fun _ ↦ Subtype.ext
  obtain ⟨w, hw⟩ : ∃ w : A ⊗[P] integralClosure P F, toIntegralClosure P A F w = ⟨v, hv⟩ :=
    toIntegralClosure_bijective_of_smooth.surjective _
  obtain ⟨x, rfl⟩ := includeLeft_surjective A A h_normal w
  exact ⟨x, congrArg Subtype.val hw⟩

/-- Let `Spec B` be the pull-back of a Galois covering `c : W ⟶ Z` with group `Δ` along
`u : Spec A ⟶ Z`, where `A` has field-valued points of characteristic zero, `B` is integral over `A`
and `p : Spec B ⟶ W` is a monomorphism. Let `σ` be the action of `Δ` on `B` compatible with the
action `s` on `W` (`specMap f` is the morphism of spectra induced by `f`). If an ideal `I` of `B`
contains the image of no nonzero element of `A` and contains all the conjugates `σ g b`, then `b` is
nilpotent. -/
lemma IsGaloisCovering.isNilpotent_of_forall_mem {R : CommRingCat} {W Z : Over (Spec R)}
    {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) {σ : Δ →* (B →ₐ[A] B)ᵐᵒᵖ}
    (hσ : ∀ g : Δ, specMap (σ g).unop ≫ p = p ≫ (s g).asHom.left) {I : Ideal B}
    (hI : I.comap (algebraMap A B) = ⊥) {b : B} (hb : ∀ g : Δ, (σ g).unop b ∈ I) :
    IsNilpotent b := by
  -- Every prime of `B` is conjugate to one containing `I`.
  refine nilpotent_iff_mem_prime.mpr fun 𝔮 h𝔮 ↦ ?_
  obtain ⟨Q, hQ, hQ_prime, h_under⟩ :
      ∃ Q ≥ I, Q.IsPrime ∧ Q.comap (algebraMap A B) = 𝔮.under A :=
    exists_ideal_over_prime_of_isIntegral (𝔮.under A) I (hI.trans_le bot_le)
  let Q' : Spec (of B) := ⟨Q, hQ_prime⟩
  let 𝔮' : Spec (of B) := ⟨𝔮, h𝔮⟩
  obtain ⟨g, hg⟩ : ∃ g : Δ, (s g).asHom.left (p Q') = p 𝔮' :=
    hG.exists_apply_eq_of_apply_eq h_char _ hp.w Q' 𝔮' (PrimeSpectrum.ext h_under.symm)
  -- `p` is injective on points, so `g` moves `Q` to `𝔮` already in `Spec B`.
  have h_move : specMap ((σ g).unop : B →+* B) Q' = 𝔮' :=
    p.injective ((congrArg (fun f ↦ f Q') (hσ g)).trans hg)
  have h_comap : Q.comap (σ g).unop = 𝔮 := congrArg PrimeSpectrum.asIdeal h_move
  exact h_comap.le (hQ (hb g))

/-- Let `Ω` be a Galois extension of a field `K`, both algebras over `A`. If all `A`-algebra maps
`B → Ω` take the same value at `z`, this value lies in `K`. -/
lemma mem_range_algebraMap_of_forall_apply_eq {A B K Ω : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Algebra A K] [Algebra A Ω]
    [IsScalarTower A K Ω] (χ : B →ₐ[A] Ω) {z : B} (hz : ∀ x : B →ₐ[A] Ω, x z = χ z) :
    χ z ∈ Set.range (algebraMap K Ω) :=
  (InfiniteGalois.mem_bot_iff_fixed _).mpr fun τ ↦ hz ((τ.restrictScalars A).toAlgHom.comp χ)

/-- Let `c : W ⟶ Z` be a Galois covering with group `Δ`, with `W` proper and `Z` separated over
`R`. Let `A` be étale over a normal domain `P`, with field-valued points of characteristic zero, and
let `Spec B` be the pull-back of `c` along `u : Spec A ⟶ Z`. If `B` is reduced and finite over `A`
and the projection `p : Spec B ⟶ W` is a monomorphism, then `B` is étale over `A`.
(Galois covering: `c` is surjective and `Δ`, acting through `s`, is simply transitive on its fibres
of points in fields of characteristic zero; `specMap f` is the morphism of spectra induced by the
ring map `f`.) -/
lemma IsGaloisCovering.etale_of_isPullback {R : CommRingCat} {W Z : Over (Spec R)} [IsProper W.hom]
    [IsSeparated Z.hom] {c : W ⟶ Z} {Δ : FiniteGrp} {s : Δ →* CategoryTheory.End W}
    (hG : IsGaloisCovering c s) (P : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    {A B : Type} [CommRing A] [Algebra P A] [Algebra.Etale P A]
    [CommRing B] [IsReduced B] [Algebra A B] [Module.Finite A B]
    (h_char : ∀ (K : Type) [Field K], (Spec (of K) ⟶ Spec (of A)) → CharZero K)
    {p : Spec (of B) ⟶ W.left} {u : Spec (of A) ⟶ Z.left} [Mono p]
    (hp : IsPullback p (specMap (algebraMap A B)) c.left u) :
    Algebra.Etale A B := by
  -- The group `Δ` acts on `B`, simply transitively on field-valued points. By
  -- `etale_of_simply_transitive` it remains to see that `A → B` is injective with image `B^Δ`.
  obtain ⟨σ, hσ, h_points⟩ := hG.exists_simply_transitive_action h_char hp
  have h_charA {K : Type} [Field K] [Algebra A K] : CharZero K :=
    h_char K (specMap (algebraMap A K))
  -- `N = A ⊗ Frac P` is a finite product of fields. Choose a point of `B` over an algebraic
  -- closure of each factor; together they form `χ`, which is injective on `A`.
  let F : Type := FractionRing P
  let N : Type := A ⊗[P] F
  let : Algebra F N := rightAlgebra
  have : Algebra.Etale F N := .of_equiv (commRight P F A)
  have : IsReduced N := isReduced_of_field F N
  have : Module.Finite F N := finite_of_free F N
  have : IsArtinianRing N := of_finite F N
  let (m : MaximalSpectrum N) : Field (N ⧸ m.asIdeal) := Quotient.field m.asIdeal
  let Ω (m : MaximalSpectrum N) : Type := AlgebraicClosure (N ⧸ m.asIdeal)
  have hN_inj : Function.Injective (algebraMap N (∀ m : MaximalSpectrum N, Ω m)) :=
    algebraMap_pi_injective fun _ ↦ RingHom.injective _
  have h_point (m : MaximalSpectrum N) : Nonempty (B →ₐ[A] Ω m) := by
    obtain ⟨y, hy⟩ : ∃ y : Spec (of (Ω m)) ⟶ W.left,
        y ≫ c.left = specMap (algebraMap A (Ω m)) ≫ u :=
      exists_point_over c.left (hG.surjective.surj _)
    exact (exists_algHom_specMap_comp_eq hp (Ω m) y hy).nonempty
  let χ : B →ₐ[A] ∀ m : MaximalSpectrum N, Ω m := .pi fun m ↦ (h_point m).some
  have hχ (x : A) : χ (algebraMap A B x) = algebraMap N _ (algebraMap A N x) := χ.commutes x
  have hA_inj : Function.Injective ((χ : B →+* ∀ m, Ω m).comp (algebraMap A B)) :=
    fun x x' h ↦ includeLeft_injective (S := P) (IsFractionRing.injective P F)
      (hN_inj ((hχ x).symm.trans (h.trans (hχ x'))))
  refine etale_of_simply_transitive (.of_comp (f := χ) hA_inj) σ h_points fun z hz ↦ ?_
  -- All points of `B` in a component `Ω m` agree on the invariant `z`, so `χ z` lies in `N`.
  have h_mem (m : MaximalSpectrum N) : χ z m ∈ Set.range (algebraMap (N ⧸ m.asIdeal) (Ω m)) := by
    let χₘ : B →ₐ[A] Ω m := (evalAlgHom _ _ m).comp χ
    refine mem_range_algebraMap_of_forall_apply_eq χₘ fun x ↦ ?_
    obtain ⟨g, hg, -⟩ := h_points (Ω m) x χₘ
    simpa [hz] using hg z
  obtain ⟨v, hv⟩ : ∃ v : N, algebraMap N (∀ m : MaximalSpectrum N, Ω m) v = χ z :=
    exists_algebraMap_pi_eq h_mem
  -- `v` is integral over `A`, and `A` is integrally closed in `N`, being smooth over normal `P`.
  have hχz_int : IsIntegral A (χ z) := .map χ (.of_finite A z)
  have hv_int : IsIntegral A v := .tower_bot hN_inj (by rwa [hv])
  obtain ⟨x, rfl⟩ : ∃ x : A, algebraMap A N x = v :=
    exists_algebraMap_eq_of_isIntegral_of_smooth hv_int
  -- The invariant `x - z` and its conjugates lie in `ker χ`, so it is nilpotent, hence zero.
  have h_ker (g : Δ) : (σ g).unop (algebraMap A B x - z) ∈ RingHom.ker χ := by
    rw [map_sub, AlgHom.commutes, hz, mem_ker, map_sub, hχ, hv, sub_self]
  have h_bot : (RingHom.ker χ).comap (algebraMap A B) = ⊥ := comap_bot_of_injective _ hA_inj
  exact ⟨x, sub_eq_zero.mp (hG.isNilpotent_of_forall_mem h_char hp hσ h_bot h_ker).eq_zero⟩

/-- The base change of a reduced scheme along a flat preimmersion is reduced: its stalks are those
of the scheme. -/
lemma isReduced_pullback_of_flat {X Y T : Scheme} (f : X ⟶ T) (g : Y ⟶ T)
    [IsReduced X] [Flat g] [IsPreimmersion g] : IsReduced (pullback f g) := by
  have (x : ↥(pullback f g)) : IsReduced ((pullback f g).presheaf.stalk x) := ⟨fun a ha ↦ by
    obtain ⟨b, rfl⟩ := (fst f g).stalkMap_surjective x a
    simp [((IsNilpotent.map_iff (stalkMap_injective_of_flat _ _)).1 ha).eq_zero]⟩
  exact isReduced_of_isReduced_stalk _

/-- If the base change of `c : W ⟶ Z` to the fibre product `Z ×_T E` is smooth of relative dimension
`0` and `Z ×_T E ⟶ E` of relative dimension `d`, then the base change of `c ≫ f : W ⟶ T` along any
map factoring through `i : E ⟶ T` is smooth of relative dimension `d`. -/
lemma smoothOfRelativeDimension_pullback_snd_comp (d : ℕ) {W Z T E K : Scheme} (c : W ⟶ Z)
    (f : Z ⟶ T) (i : E ⟶ T) (ψ : K ⟶ E) [SmoothOfRelativeDimension d (snd f i)]
    [SmoothOfRelativeDimension 0 (snd c (fst f i))] :
    SmoothOfRelativeDimension d (snd (c ≫ f) (ψ ≫ i)) := by
  have h_comp : SmoothOfRelativeDimension d (snd c (fst f i) ≫ snd f i) := by
    simpa using smoothOfRelativeDimension_comp 0 d (snd c (fst f i)) (snd f i)
  have h_square : IsPullback (fst c (fst f i)) (snd c (fst f i) ≫ snd f i) (c ≫ f) i :=
    .paste_vert (.of_hasPullback _ _) (.of_hasPullback _ _)
  exact (smoothOfRelativeDimension_isStableUnderBaseChange d).1
    ((IsPullback.of_hasPullback (c ≫ f) (ψ ≫ i)).of_right' h_square) h_comp

/-- Let `c : W ⟶ Z` be a Galois covering over `Spec R` for a domain `R`: `c` is surjective, and a
finite group `Δ` acts on `W` over `Z` through `s`, simply transitively on the fibres over points
with values in fields of characteristic 0. Suppose `W` is proper and reduced and `Z` is separated
and smooth of relative dimension `d`. Then for any field `k` of characteristic 0 into which `R`
injects, the base change of `W` to `k` is smooth of relative dimension `d` over `Spec k`
(`specMap f` is the morphism of spectra induced by the ring map `f`). -/
lemma IsGaloisCovering.smoothOfRelativeDimension_baseChange {R : CommRingCat} [IsDomain R]
    {W Z : Over (Spec R)} [IsProper W.hom] [IsSeparated Z.hom] {c : W ⟶ Z} {Δ : FiniteGrp}
    {s : Δ →* CategoryTheory.End W} (hG : IsGaloisCovering c s) (d : ℕ)
    [IsReduced W.left] [SmoothOfRelativeDimension d Z.hom] (k : Type) [Field k] [CharZero k]
    [Algebra R k] [FaithfulSMul R k] :
    SmoothOfRelativeDimension d (pullback.snd W.hom (specMap (algebraMap R k))) := by
  -- Pass to the function field of `R`, through which `R → k` factors. There `c` becomes a finite
  -- map `q` from a reduced scheme to a smooth one, and `q` is étale by `etale_of_isPullback`.
  let E : Type := (Spec R).functionField
  let ι : Spec (of E) ⟶ Spec R := (Spec R).fromSpecStalk (genericPoint (Spec R))
  have hι : ι = specMap (algebraMap R E) := fromSpecStalk_eq R _
  let ψ : E →+* k := IsFractionRing.lift (FaithfulSMul.algebraMap_injective R k)
  have hψ : specMap ψ ≫ ι = specMap (algebraMap R k) := by
    have h_comp : ψ.comp (algebraMap R E) = algebraMap R k := lift_comp _
    rw [hι, ← h_comp, ← Spec.map_comp, ← ofHom_comp]
  -- The generic fibre of `Z`, and the pull-back `q` of `c` to it.
  let π : pullback Z.hom ι ⟶ Z.left := fst Z.hom ι
  let q : pullback c.left π ⟶ pullback Z.hom ι := snd c.left π
  have h_char (K : Type) [Field K] (y : Spec (of K) ⟶ pullback Z.hom ι) : CharZero K :=
    (charZero_iff (Spec.preimage (y ≫ snd Z.hom ι)).hom.injective).1 ψ.charZero
  -- The generic fibre of `W` is reduced, and `q` has finite fibres.
  have : IsReduced (pullback c.left π) := isReduced_pullback_of_flat c.left π
  have : AlgebraicGeometry.Surjective c.left := hG.surjective
  have h_fibre (x : ↥(pullback c.left π)) : (q ⁻¹' {q x}).Finite :=
    hG.finite_preimage_singleton h_char (fst c.left π).injective q condition x
  have : LocallyQuasiFinite q := of_finite_preimage_singleton q (q.surjective.forall.2 h_fibre)
  have : IsFinite q := .of_isProper_of_locallyQuasiFinite q
  -- By base change along `ψ` it suffices that `q` is smooth of relative dimension `0`.
  suffices h_zero : SmoothOfRelativeDimension 0 q by
    rw [← hψ, ← c.w]
    exact smoothOfRelativeDimension_pullback_snd_comp d c.left Z.hom ι (specMap ψ)
  refine ⟨fun x ↦ ?_⟩
  -- Near `q x`, over an affine open `V`, the generic fibre of `Z` is étale over a polynomial ring
  -- over the function field; apply `etale_of_isPullback` with this ring as `P`.
  obtain ⟨U, -, V, hV, hx, hVU, h_smooth⟩ :=
    (smoothOfRelativeDimension_iff d (snd Z.hom ι)).1 inferInstance (q x)
  have hU : U ≠ ⊥ := fun h ↦ by simpa [h] using hVU hx
  obtain rfl : U = ⊤ := U.eq_bot_or_top.resolve_left hU
  have hV' : IsAffineOpen (q ⁻¹ᵁ V) := hV.preimage q
  refine ⟨V, hV, q ⁻¹ᵁ V, hV', hx, le_rfl, etale_iff_isStandardSmoothOfRelativeDimension_zero.1 ?_⟩
  let P : Type := MvPolynomial (Fin d) Γ(Spec (of E), ⊤)
  obtain ⟨f, hf_etale⟩ : ∃ f : P →+* Γ(pullback Z.hom ι, V), f.Etale :=
    h_smooth.exists_etale_mvPolynomial.imp fun _ ↦ And.right
  have h_finite : (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom.Finite := by
    simpa only [← q.app_eq_appLE] using q.finite_app V hV
  have h_affine : IsPullback (Spec.map (q.appLE V (q ⁻¹ᵁ V) le_rfl)) hV'.fromSpec hV.fromSpec q :=
    isPullback _ _ _ _ (hV.SpecMap_appLE_fromSpec q hV' le_rfl).symm (by simp)
  -- `hf_etale` and `h_finite` become instances for the algebra structures given by the two maps
  algebraize [f, (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom]
  exact hG.etale_of_isPullback P (fun K _ y ↦ h_char K (y ≫ hV.fromSpec))
    (h_affine.flip.paste_horiz (.of_hasPullback c.left π))

end GaloisCovers

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassAinfWittCFlat _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over an ℓ-adic
integer ring, a comparison of length with cardinality.

* `New.card_eq_pow_length`: over an ℓ-adic integer ring R with residue field k, a module of finite
  length has #k ^ length elements.
* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Three imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring;
* `New.PadicIntegerRing R ℓ`: R is a discrete valuation ring of characteristic 0, finite and free
  over ℤ_ℓ, with finite quotients by nonzero ideals.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open _root_.Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open _root_.PadicInt _root_.IsDiscreteValuationRing _root_.NeZero _root_.IsLocalRing _root_.Module _root_.IntermediateField _root_.minpoly _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Nat _root_.Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

/-- The coefficient rings are directed by inclusion. -/
instance instIsDirectedOrderCoeffRing : IsDirectedOrder (CoeffRing ℓ) :=
  -- `CoeffRing ℓ` is the range of a monotone map on the lattice of finite Galois extensions
  have h_mono : Monotone fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
      K.toSubalgebra.restrictScalars ℤ_[ℓ] := fun _ _ h_le ↦ h_le
  (monotone_const.inf h_mono).directed_le.directedOn_range.isDirectedOrder

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.LatticeCovolumes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasurableEquiv end GRHReadable.MeasurableEquiv
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, if `E` contains a
  primitive 5040th root of unity.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

section FundamentalDomains

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety _root_.ZSpan _root_.GRHReadable.MeasurableEquiv _root_.MeasurableEquiv _root_.MeasureTheory.MeasurableEquiv _root_.NumberField.mixedEmbedding

variable {E n : Type*} [Field E] [CMType E] [Fintype n]

/-- The group of the vectors `(t v * Im Φ_v(s))_v`, for integers `s` of the CM field `E` with
`star s = -s`; here `Φ` is the CM type. -/
noncomputable def Filling.imSkewLattice (t : InfinitePlace E → ℝ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjoint (𝓞 E)).map
    (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (Φ v s.val).im)
      (by simp [funext_iff, mul_add]))

end FundamentalDomains

/-! ## Lattices with an integral Gram matrix -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

omit [CompactSpace 𝒪[F]] in
lemma isOpen_proIwahori : (proIwahori : Subgroup (GL n F)).IsOpen := (residuePreimage ..).isOpen

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

section

omit [CompactSpace 𝒪[F]]

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
/-- For `i ≠ j` (hypothesis `hij`), the transvection `1 + a E_ij` lies in `New.proIwahori` when `a`
lies in the maximal ideal, or when `a` is integral and `i < j`. -/
lemma transvectionGL_mem_proIwahori {a : F} (ha : v a < 1 ∨ v a ≤ 1 ∧ i < j) :
    transvectionGL hij a ∈ proIwahori := by
  -- Entry by entry: the identity plus `a` at `(i, j)`, and `i ≠ j` keeps `a` off the diagonal.
  simp [transvection, Matrix.single, Matrix.one_apply]
  grind [zero_le, one_pos]

/-! ### Decompositions -/

/-! ### Conjugation by the torus and the operators `U_t` -/

end

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.ToricTower
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.IsCell end GRHReadable.New.Variety.IsCell
namespace GRHReadable.New.Variety.periodicSeq end GRHReadable.New.Variety.periodicSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Wang sequence on C × Bℕ, lines, and root systems of units via periodic sequences

Write Bℕ for the one-object category of the monoid ℕ. A functor on C × Bℕ (`New.Variety.TimesBNat`)
is a functor Y on C with an endomorphism γ. Its cohomology plays the part of that of the homotopy
quotient by γ. Cohomology is Hⁿ(Y, F) = Extⁿ(ℤ[Y], F) in functors to abelian groups. Y is a line
over a functor U on C (`New.Variety.IsLine`) if a map from Y to U is bijective on cohomology. Root
systems of a unit are defined on O_C-algebras, twisted by the character s ↦ (ε^s)^♯. For a unit `v`
of a `p`-adic test (`New.Variety.PadicTest`: its ring `ProdRing` is a product of cells `Cell j`,
`TiltRing` is its tilt, and `algFunctor` sends it to `ProdRing` as an O_C-algebra), they form a line
for the coefficients `tilt ⋙ moduleCoeff (tensorCoeff M)`, provided `moduleCoeff (tensorCoeff M)` is
acyclic on perfect rings (`New.Variety.IsAcyclicOnPerfect`). This is proved by representing them,
through tilting, by the ring of periodic sequences. There the twist becomes the shift.

## Main definitions and results

* `New.Variety.TimesBNat.shortExact_wangComplex`: the short exact sequence
  0 → ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] → 0 (`New.Variety.TimesBNat.wangComplex`;
  `New.Variety.TimesBNat.shortExact_induced` is the same with the two maps written out). Its long
  exact sequence is the Wang sequence, since Y × ℕ on C × Bℕ has the cohomology of Y on C
  (`New.Variety.TimesBNat.isLine_fst`).
* `New.Variety.IsLine.of_acyclic`: a criterion for Y to be a line over a representable functor
  Hom(A, −), in terms of the kernel and cokernel of γ - 1 on coefficients
  (`New.Variety.KoszulExact`).
* `New.Variety.compatibleRoots`: A ↦ characters ℚ≥0 → A, that is, elements with a compatible system
  of n-th roots for all n ≥ 1.
* `New.Variety.CompatibleRootsAreLines`: the property of coefficients F and a functor ψ to
  O_C-algebras that the root systems of every unit of every ψ(A) form a line (`New.Variety.IsLine`)
  over Hom(A, −).
* `New.Variety.periodicSeq.koszulExact_shift`: in characteristic `p`, the constants contain the
  kernel of the shift minus the identity, and this map is onto (`New.Variety.KoszulExact`). This
  also holds after tensoring with a module.
* `New.Variety.PadicTest.isLine_compatibleRoots`: if `moduleCoeff (tensorCoeff M)` is acyclic on
  perfect rings (`New.Variety.IsAcyclicOnPerfect`), root systems of `v` have flat base change
  (`New.Variety.HasFlatBaseChange`) and form a line (`New.Variety.IsLine`) for the coefficients
  `tilt ⋙ moduleCoeff (tensorCoeff M)`.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.

## Relation to the literature

Known result: Faltings' toric towers and their Koszul complexes. Here the variables are treated one
at a time, and the discrete monoid generated by one automorphism replaces continuous cohomology of
Z_p^d, so that Wang sequences replace the Koszul complex. Source: P. Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5; Bhatt, Morrow, Scholze
2018, Lemma 7.3; Stacks project, tag 0EBS; G. Faltings, p-adic Hodge theory, J. Amer. Math. Soc. 1
(1988).
-/

noncomputable section

/-!
## Homotopy quotients on C × Bℕ, the Wang sequence and lines

`IsBijective (.restrict φ F) (freeAbMap u)` says that Hⁿ(Y, F) → Hⁿ(Y', F ∘ φ) along u : Y' → Y ∘ φ
is bijective for all n.
-/

namespace New.Variety

/-!
## Compatible root systems twisted by ε

`New.Period.epsPow` is the chosen homomorphism s ↦ ε^s from ℚ to the tilt O^♭ of O_C. The symbol ♯
is Mathlib's `PreTilt.untilt`.

* `New.Variety.compatibleRoots.atOne`: the value at 1. The twist does not change it, since ε^♯ = 1.
-/

/-!
## Periodic sequences and root systems of a unit of a test

A root system of a unit `v` of a `p`-adic test (`New.Variety.PadicTest`) is a character of `ℚ≥0`
with value `v` at `1`.

* `New.Variety.periodicSeq.koszulExact_shift`: the constants contain the kernel of the shift minus
  the identity, and this map is onto.
* `New.Variety.periodicSeq.existsUnique_hom`: the universal property, over one domain.
* `New.Variety.PadicTest.isLine_compatibleRoots`: the root systems of a unit have flat base change
  and form a line.
-/

section KummerTorsor

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CommAlgCat _root_.Filter _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset _root_.Pi _root_.CategoryTheory.Pi _root_.Finset.Pi _root_.IsScalarTower _root_.Fin _root_.CategoryTheory.ShortComplex _root_.ModuleCat _root_.PreTilt _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Finset.Nat _root_.AddConstMapClass

variable {p : ℕ} [ThePrime p] (R : Type _) [CommRing R] [Algebra OFlat R]

open _root_.GRHReadable.New.Variety.periodicSeq _root_.Multiplicative _root_.NeZero _root_.NNRat _root_.GRHReadable.New.Variety.IsCell _root_.Submonoid _root_.Equiv _root_.CategoryTheory.MonoidalCategory _root_.ModuleCat.MonoidalCategory

variable {R} {M : ModuleCat OFlat} {D E : Type*} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]

/-- The factorial of a natural number is not zero. -/
instance instNeZeroNatFactorial_solutions {n : ℕ} : NeZero n ! := ⟨factorial_ne_zero n⟩

end KummerTorsor

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

section Frobenius

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ)

/-- The multiset `J` of integers lists the Hodge–Tate jumps of `ρ` at `γ`: for every integer `u`,
the multiplicity `jump ρ γ u` equals the number of times `u` occurs in `J`. -/
def HasJumps (J : Multiset ℤ) : Prop := ∀ u : ℤ, jump ρ γ u = Multiset.count u J

end Frobenius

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateForms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semilinear forms of given weight: independence, finiteness, and jumps read off a basis

`New.Period.hodgeTateMaps ρ γ u` is the `PadicAlgCl p`-space of `γ`-semilinear maps `f : T → ℂ_[p]`
with `f (ρ g x) = χ(g) ^ (-u) • toGp g • f x` for `g` near `1`. Here `toGp` is the map to `Gp p`
given by the instance `[OverGp Γ p]`, and the instance `[ThePrime p]` fixes `p` as a prime. For
`toGp` of open image and `T` finite over `R`:
* `New.Period.hodgeTateMaps.mem_span_same_weight`: a map of weight `u` in the `ℂ_[p]`-span of maps
  `f i` of weights `k i` lies in the `PadicAlgCl p`-span of those with `k i = u`;
* `New.Period.finite_hodgeTateMaps`: each space has finite dimension;
* `New.Period.hasJumps_of_basis`: the weights of a `ℂ_[p]`-basis of such maps are the jumps
  (`New.Period.HasJumps`).

The input is that an element of `ℂ_[p]` fixed near `1` is algebraic, and is zero if it is fixed
after twisting by a nonzero power of `χ`.

Notions from other files:
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp : Γ → G_p` of the filter
  of neighbourhoods of the identity.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`); for
  `g : Γ`, `χ g` means χ applied to `toGp g`.
* `New.Period.jump`, `New.Period.HasJumps`: the multiplicity of the jump u is the dimension over
  `PadicAlgCl p` of `hodgeTateMaps ρ γ u`; a multiset J of integers gives the jumps if each u occurs
  in J with that multiplicity.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

namespace New.Period

open _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.RingHomClass _root_.FaithfulSMul

variable {p : ℕ} [ThePrime p] {Γ R T : Type*}
  {ι : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [OverGp Γ p]
  {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-- For an R-basis b of T indexed by ι, the C_p-linear isomorphism from γ-semilinear maps f: T →
C_p to C_p^ι sending f to its values f(b_i). -/
noncomputable def evalOnBasis (b : Basis ι R T) : (T →ₛₗ[toRingHom γ] ℂ_[p]) ≃ₗ[ℂ_[p]] ι → ℂ_[p] :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ LinearMap.id.flip (b i)) <| by
    refine ⟨fun f g hfg ↦ b.ext (congrFun hfg), fun c ↦ ?_⟩
    -- With `ℂ_[p]` an `R`-algebra through `γ`, semilinear maps are the `R`-linear ones.
    let := γ.toAlgebra
    exact ⟨⟨(b.constr ℕ c).toAddHom, (b.constr ℕ c).map_smul'⟩, funext (b.constr_basis ℕ c)⟩

/-- The algebraic closure `PadicAlgCl p` of `ℚ_p` is algebraic over `ℤ_[p]`. -/
instance instIsAlgebraicPadicIntPadicAlgCl_solutions : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) :=
  IsFractionRing.comap_isAlgebraic_iff.mpr (PadicAlgCl.isAlgebraic _)

variable [F : Module.Finite R T]

/-- If `T` is finite over `R`, the `γ`-semilinear maps `T → ℂ_[p]` form a finite-dimensional
`ℂ_[p]`-space. -/
instance instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions : Module.Finite ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p]) := by
  -- a semilinear map is determined by its values on finitely many generators of `T`
  obtain ⟨n, x, hx⟩ := F.exists_fin
  exact .of_injective (pi fun i ↦ id.flip (x i)) fun f g hfg ↦ ext_on_range hx (congrFun hfg)

/-- Let `toGp` have open image (as the instance `OverGp Γ p` gives) and T be finite over R. Here
`hodgeTateMaps ρ γ k` is the Q̄_p-space of γ-semilinear maps f : T → ℂ_p with f(ρ g x) = χ(g)^(−k) •
toGp(g) • f(x) for g near 1, where χ is the cyclotomic character. If f_i lies in
`New.Period.hodgeTateMaps` for k_i, and φ in `New.Period.hodgeTateMaps` for u lies in the ℂ_p-span
of the f_i, then φ lies in the ℚ̄_p-span of the f_i with k_i = u. -/
lemma hodgeTateMaps.mem_span_same_weight {k : ι → ℤ} {f : ι → T →ₛₗ[toRingHom γ] ℂ_[p]}
    (hf : ∀ i : ι, f i ∈ hodgeTateMaps ρ γ (k i)) {u : ℤ} {φ : T →ₛₗ[toRingHom γ] ℂ_[p]}
    (hφ : φ ∈ hodgeTateMaps ρ γ u) (hφ_span : φ ∈ span ℂ_[p] (Set.range f)) :
    φ ∈ span (PadicAlgCl p) (f '' {i : ι | k i = u}) := by
  -- Write `φ = ∑ c i • f (a i)` with the `f (a i)` linearly independent. Comparing the actions on
  -- both sides gives `χ(g) ^ (k (a i) - u) • g • c i = c i` near `1`; so `c i` is algebraic if
  -- `k (a i) = u` (Ax–Sen–Tate), and zero otherwise (Tate's vanishing theorem).
  obtain ⟨n, x, hx⟩ : ∃ (n : ℕ) (x : Fin n → T), span R (Set.range x) = ⊤ := F.exists_fin
  obtain ⟨κ, a, -, h_span, h_indep⟩ := exists_linearIndependent' ℂ_[p] f
  have := h_indep.finite
  let := Fintype.ofFinite κ
  obtain ⟨c, rfl⟩ : ∃ c : κ → ℂ_[p], ∑ i, c i • (f ∘ a) i = φ :=
    (mem_span_range_iff_exists_fun ℂ_[p]).mp (h_span.ge hφ_span)
  have h_coeff : ∀ i : κ,
      ∀ᶠ g : Gp p in nhds 1, (cyclotomicGp g ^ (-u + k (a i))).val • g • c i = c i := by
    -- It suffices to prove this at `toGp g` for `g` near 1 in `Γ`.
    suffices h_near : ∀ᶠ g : Γ in nearOne Γ,
        ∀ i : κ, (χ g ^ (-u + k (a i))).val • toGp g • c i = c i from
      eventually_all.mp (nhds_one_le_map_nearOne Γ (mem_map.mpr h_near))
    filter_upwards [eventually_all.mpr fun l ↦ hφ (x l),
      eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ hf (a i) (x l)] with g hgφ hgf
    -- The two combinations agree after composing with the surjection `ρ g`: test on generators.
    have h_eq : ∑ i, ((χ g ^ (-u + k (a i))).val • toGp g • c i) • (f ∘ a) i =
        ∑ i, c i • (f ∘ a) i := by
      refine (cancel_right (ρ.apply_bijective g).surjective).mp (ext_on_range hx fun l ↦ ?_)
      simpa [hgf, smul_sum, smul_smul, zpow_add] using (hgφ l).symm
    exact Fintype.linearIndependent_iffₛ.mp h_indep
      (fun i ↦ (χ g ^ (-u + k (a i))).val • toGp g • c i) c h_eq
  refine sum_mem fun i _ ↦ ?_
  by_cases hu : u = k (a i)
  · -- weight `u`: `c i` is fixed near `1`, hence algebraic (Ax–Sen–Tate)
    have h_fixed : ∀ᶠ g : Gp p in nhds 1, g • c i = c i := by simpa [hu] using h_coeff i
    obtain ⟨y, hy⟩ := exists_algebraic_of_fixed_near_one h_fixed
    rw [hy, PadicComplex.coe_eq, _root_.algebraMap_smul]
    exact smul_mem _ _ (subset_span ⟨a i, hu.symm, rfl⟩)
  · -- another weight: `c i` is fixed after a nonzero twist, hence zero (Tate)
    have h_twist : ∀ᶠ g : Gp p in nhds 1,
        (cyclotomicGp g ^ (-u + k (a i))).val • g • c i = (cyclotomicGp g ^ (0 : ℤ)).val • c i := by
      simpa using h_coeff i
    have hc_zero : c i = 0 := tate_eq_zero_of_cyclotomicGp_twist (neg_add_eq_zero.not.mpr hu)
      h_twist
    simp [hc_zero]

/-- If `toGp` has open image (as the instance `OverGp Γ p` gives) and T is finite over R, the
ℚ̄_p-space `New.Period.hodgeTateMaps` for γ and u is finite-dimensional, for every integer u. -/
instance finite_hodgeTateMaps (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps ρ γ u) := by
  -- Finitely many `f i` in the space have the same span over `ℂ_[p]` as the space itself; by
  -- `hodgeTateMaps.mem_span_same_weight` they span it over `PadicAlgCl p`.
  obtain ⟨f, hf, h_span, -⟩ := exists_fun_fin_finrank_span_eq ℂ_[p]
    (hodgeTateMaps ρ γ u : Set (T →ₛₗ[toRingHom γ] ℂ_[p]))
  have h_le : hodgeTateMaps ρ γ u ≤ span (PadicAlgCl p) (f '' {i | u = u}) := fun φ hφ ↦
    hodgeTateMaps.mem_span_same_weight hf hφ (h_span.ge (subset_span hφ))
  exact .of_fg ((fg_span (toFinite _)).of_le h_le)

/-- Let `toGp` have open image (as the instance `OverGp Γ p` gives) and T be finite over R. If
a ℂ_p-basis b of the γ-semilinear maps has each `b i` in `New.Period.hodgeTateMaps` for `u i`, then
the `u i` are the jumps (`New.Period.HasJumps`). -/
lemma hasJumps_of_basis [Fintype ι] {u : ι → ℤ} {b : Basis ι ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p])}
    (hb_mem : ∀ i : ι, b i ∈ hodgeTateMaps ρ γ (u i)) :
    HasJumps ρ γ (univ.val.map u) := by
  intro v
  -- The space of weight `v` is spanned over `PadicAlgCl p` by the basis vectors with `u i = v`.
  have h_span : hodgeTateMaps ρ γ v = span (PadicAlgCl p) (b '' {i : ι | u i = v}) := by
    refine le_antisymm (fun φ hφ ↦ hodgeTateMaps.mem_span_same_weight hb_mem hφ (b.mem_span φ))
      (span_le.mpr ?_)
    rintro _ ⟨i, rfl, rfl⟩
    exact hb_mem i
  -- These vectors are independent, so the dimension is their number.
  have h_indep : LinearIndependent (PadicAlgCl p) fun i : {i : ι | u i = v} ↦ b i :=
    (b.linearIndependent.restrict_scalars' _).comp _ Subtype.val_injective
  rw [jump, h_span, image_eq_range, finrank_span_eq_card h_indep, Multiset.count_map]
  simp [eq_comm, Fintype.card_subtype, card_def]

end New.Period
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.FixedRatios
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1

The period ring `B = B⁺[1/μ]` (`New.Period.Bmax`, `New.Period.BPlus`) lies inside `B_dR`, and `φ`
denotes its Frobenius. This file shows that bounded poles of the `φ^n y` control the denominators
of `y` in `μ`, and that a `φ`-fixed element of `B` lying in `B_dR⁺` is in `ℚ_[p]`. Using charts
(`New.Lift.Chart`), it shows that a ratio of two periods that is fixed by an open subgroup of `G_p`
lies in `W(𝔽_q)[1/p]` for some `q`.

## Main definitions and results

* `New.Period.pow_smul_mem_range_BPlus`: if the image of `φ^n(y)` in `B_dR` lies in
  `t^(−a)B_dR⁺` for every `n ≥ 0`, then `ν^a y` lies in the image of `B⁺` for every `ν` in `A_inf`
  divisible by `μ`.
* `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`: kernel in the fundamental exact sequence: an
  element `y` of `B` with `φ(y) = y` whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_[p]`.
* `New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, `New.Period.Bmax.exists_witt_ratio`: a
  ratio of two periods that is fixed by an open subgroup of `G_p` lies in `W(𝔽_q)[1/p]` for some
  `q`, for a given chart and in general.

Notions from other files:
* `New.Period.BdRPlus`: the ξ-adic completion of B⁺, with fraction field `New.Period.BdR`.
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Lift.Chart.bicommutant`: the S-algebra S_B of the y in B⁺ whose multiplication commutes with
  every S-linear endomorphism of B⁺ that keeps the image of A_max.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

/-! ## Bounded poles and φ-fixed elements of B in B_dR⁺ -/

namespace New.Period

open _root_.Algebra _root_.IsScalarTower _root_.IsLocalization.Away _root_.algebraMap _root_.GRHReadable.Function _root_.Function

variable {p : ℕ} [ThePrime p]

/-- Let y ∈ B, a ∈ ℕ, and let ν ∈ A_inf be divisible by μ. If the image of φ^n(y) in B_dR lies
in t^(−a)B_dR^+ for every n ≥ 0, then ν^a y lies in the image of B^+.

Here φ^n(y) is the action of `(ofAdd n, 1)` in `FrobGal`, and `hodgeFil (-a)` is t^(−a)B_dR^+. -/
lemma pow_smul_mem_range_BPlus (y : Bmax) (a : ℕ) {ν : Ainf} (hν : mu ∣ ν)
    (hy : ∀ n : ℕ, ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-a)) :
    ∃ c : BPlus, c = ν ^ a • y := by
  -- Write `ν = μ s` and `μ ^ N ν ^ a y = c` with `c` in `BPlus`. As long as `N > 0`, `μ` divides
  -- `c` and can be cancelled, so `N` goes down to `0`.
  obtain ⟨s, hs⟩ : ∃ s : Ainf, ν = mu * s := hν
  obtain ⟨N, c, hc⟩ : ∃ (N : ℕ) (c : BPlus),
      ν ^ a • y * algebraMap BPlus Bmax (mu : BPlus) ^ N = algebraMap BPlus Bmax c :=
    surj (mu : BPlus) (ν ^ a • y)
  induction N generalizing c with
  | zero => exact ⟨c, by simpa using hc.symm⟩
  | succ N ih =>
    obtain ⟨d, rfl⟩ : (mu : BPlus) ∣ c := by
      -- `μ` divides whatever has `θ (φ^n ·) = 0` for all `n`, in `Ainf` and hence in `BPlus`;
      -- and `θ (φ^n c) = 0` means `φ^n c ∈ hodgeFil 1`
      refine c.dvd_of_thetaBPlus_frobEnd_eq_zero mu_dvd_of_theta_frobEnd fun n ↦ ?_
      rw [← thetaBdR_algebraMap_BPlus, ← algebraMap_mem_hodgeFil_one_iff]
      set w : BdRPlus := ↑(frobEnd^[n] s ^ a) * ↑(frobEnd^[n] mu) ^ (a + (N + 1)) with hw
      -- apply `φ^n` to `hc` and map it to `BdR`
      have h_eq :
          (((frobEnd^[n] c : BPlus) : BdRPlus) : BdR) = ↑((⟨.ofAdd n, 1⟩ : FrobGal) • y) * ↑w := by
        have hc_frob : (((⟨.ofAdd n, 1⟩ : FrobGal) • algebraMap BPlus Bmax c : Bmax) : BdR) =
            (((⟨.ofAdd n, 1⟩ : FrobGal) •
              (ν ^ a • y * algebraMap BPlus Bmax (mu : BPlus) ^ (N + 1)) : Bmax) : BdR) := by
          rw [hc]
        simpa [hs, hw, smul_def, ← algebraMap_apply, FrobGal.smul_def, pow_add, mul_pow,
          mul_comm, mul_left_comm, mul_assoc] using hc_frob
      -- `ξ` divides `φ^n μ`, so `w ∈ hodgeFil (a + N + 1)`, while `φ^n y ∈ hodgeFil (-a)`
      have h_xi : xi ∣ frobEnd^[n] mu := theta_eq_zero_iff_xi_dvd.mp (theta_iterate_frobEnd_mu n)
      have hw_mem : (w : BdR) ∈ hodgeFil (a + (N + 1) : ℕ) :=
        algebraMap_mem_hodgeFil_iff_xi_pow_dvd.mpr
          ((pow_dvd_pow_of_dvd (map_dvd _ h_xi) _).mul_left _)
      simpa only [h_eq] using hodgeFil_anti (by lia) (mul_mem_hodgeFil (hy n) hw_mem)
    -- cancel one factor `μ` in `hc`
    refine ih d ((algebraMap_isUnit (mu : BPlus)).mul_left_cancel ?_)
    rw [← map_mul, ← hc]
    ring

end New.Period

/-!
## Regularity of the period ring B

A chart (`New.Lift.Chart`) is a map `W(𝔽_q)⟦X⟧ → A_inf` with image `S = c.S`, sending `X` to
`z = c.z`. For `j : Γ → G_p`, `c.IsChartOf j` says that every `g` in `G_p` that fixes `θ(S)`
pointwise lies in `j Γ`. `c.extendToBPlus f` extends an `S`-linear map `f` of `A_inf` to `B⁺`,
linearly over `c.bicommutant`. `New.Period.localFieldOf Γ` is the subfield of `Q̄_p` fixed by `j Γ`,
and `New.Lift.WittFq f` is `W(𝔽_{p^f})`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

section HodgeFrame

open _root_.GRHReadable.Matrix _root_.Matrix _root_.nonZeroDivisors _root_.GRHReadable.New.Period.BdRPlus _root_.IsDiscreteValuationRing _root_.IsScalarTower _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Units _root_.Filter _root_.algebraMap

variable {p : ℕ} [ThePrime p] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  [Algebra A (PadicAlgCl p)] [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

/-- The matrix `W · diag (t ^ k i)` over `B_dR`, where `t` is the period `tUnit`. -/
noncomputable def hodgeMatrix (W : Matrix ι ι BdRPlus) (k : ι → ℤ) : Matrix ι ι BdR :=
  W.map (↑) * diagonal fun i ↦ ((tUnit ^ k i : BdRˣ) : BdR)

/-- The columns of `P` are Hodge–Tate vectors of weights `k` for the semilinear map
`v ↦ N (g • v)` of `ℂ_p ^ ι`: it multiplies the column `j` by `χ(g) ^ (-k j)`, where `χ` is the
cyclotomic character. -/
def IsHodgeTateFrame (N P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) (g : Gp p) : Prop :=
  ∀ j : ι, N *ᵥ (g • P.col j) = ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • P.col j

omit [DecidableEq ι] in
/-- In the coordinates given by a Hodge–Tate frame `P`, the map `v ↦ N (g • v)` acts on the
coordinate `j` by `x ↦ χ(g) ^ (-k j) • g • x`. -/
lemma IsHodgeTateFrame.mulVec_twist {N P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    (h_frame : IsHodgeTateFrame N P k g) (w : ι → ℂ_[p]) :
    P *ᵥ (fun j : ι ↦ ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • w j) =
      N *ᵥ (g • (P *ᵥ w)) := by
  funext i
  have h_entry (j : ι) : ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • P i j =
      ∑ m, N i m * g • P m j := (congrFun (h_frame j) i).symm
  calc (P *ᵥ fun j ↦ ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • w j) i
      = ∑ j, (((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • P i j) * g • w j := by
        simp only [mulVec, dotProduct, mul_smul_comm, smul_mul_assoc]
    _ = ∑ j, ∑ m, N i m * g • P m j * g • w j := by simp only [h_entry, sum_mul]
    _ = ∑ m, ∑ j, N i m * g • P m j * g • w j := sum_comm
    _ = (N *ᵥ (g • (P *ᵥ w))) i := by simp [mulVec, dotProduct, smul_sum, mul_sum, mul_assoc]

/-- `Y`, `W`, `k` form a Hodge frame for the matrix `U` over `B_dR` and the family `N` along the
filter `F` on `Γ`: the algebraic, integral, fixed change of basis `Y` turns `U` into the invariant
matrix `W · diag (t ^ k i)` with `W` invertible over `B_dR⁺`. -/
structure IsHodgeFrame {Γ : Type*} [Group Γ] [OverGp Γ p] (F : Filter Γ) (N : Γ → Matrix ι ι A)
    (U : Matrix ι ι BdR) (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus)
    (k : ι → ℤ) : Prop where
  /-- The matrix `W` is invertible over `B_dR⁺`. -/
  isUnit : IsUnit W
  /-- The entries of `Y` are fixed by `g`, eventually along `F`. -/
  eventually_map_eq : ∀ᶠ g : Γ in F, (Y : Matrix ι ι (PadicAlgCl p)).map (toGp g) = Y
  /-- The product `U Y` is `W · diag (t ^ k i)`. -/
  mul_map_eq : U * (Y : Matrix ι ι (PadicAlgCl p)).map (↑) = hodgeMatrix W k
  /-- The matrix `W · diag (t ^ k i)` is fixed by `M ↦ N g * g • M`, eventually along `F`. -/
  eventually_mul_smul_eq :
    ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k
  /-- The entries of `Y` are integral. -/
  norm_le_one : ∀ i l : ι, ‖Y i l‖ ≤ 1

/-- If `W · diag (t ^ k i)` is fixed by `M ↦ N * g • M`, then `θ(W)` is a Hodge–Tate frame of
weights `k` at `g` for `N`, whose entries are read in `ℂ_[p]`. -/
lemma isHodgeTateFrame_of_hodgeMatrix {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {N : Matrix ι ι A}
    {g : Gp p} (h_inv : N.map (↑) * g • hodgeMatrix W k = hodgeMatrix W k) :
    IsHodgeTateFrame (N.map fun a : A ↦ ((a : PadicAlgCl p) : ℂ_[p])) (W.map thetaBdR) k g := by
  intro l
  funext i
  -- Cancel `t ^ k l` in the entry `(i, l)` of `h_inv`, using `g • t ^ k l = χ(g) ^ k l • t ^ k l`.
  have h_entry : (∑ m, (N i m : PadicAlgCl p) • g • W m l) *
      algebraMap ℤ_[p] BdRPlus ((cyclotomicGp g ^ k l : ℤ_[p]ˣ) : ℤ_[p]) = W i l := by
    apply IsFractionRing.injective BdRPlus BdR
    -- Without `-val_zpow_eq_zpow_val`, `simp` splits `↑(tUnit ^ k l)` before `smul_tUnit_zpow`.
    simpa [smul_tUnit_zpow, ← mul_assoc, ← IsScalarTower.algebraMap_apply, ← sum_mul,
      -val_zpow_eq_zpow_val, Algebra.smul_def, hodgeMatrix, diagonal, Matrix.mul_apply] using
      congrFun₂ h_inv i l
  -- Apply `θ` and move the power of `χ(g)` to the other side.
  have h_theta : cyclotomicGp g ^ k l • ∑ m, ((N i m : PadicAlgCl p) : ℂ_[p]) *
      g • thetaBdR (W m l) = thetaBdR (W i l) := by
    simp [← h_entry, Units.smul_def, mul_comm, mul_left_comm, PadicComplex.coe_eq, Algebra.cast,
      smul_sum, Algebra.smul_def, sum_mul]
  rw [_root_.zpow_neg]
  exact eq_inv_smul_iff.2 h_theta

/-- Every matrix `U` over `B_dR` is `W · diag (t ^ k i)` for a matrix `W` over `B_dR⁺`: write a
common denominator of the entries of `U` as `u * t ^ d` with `u` a unit, and take `k i = -d`. -/
lemma exists_eq_hodgeMatrix (U : Matrix ι ι BdR) :
    ∃ (W : Matrix ι ι BdRPlus) (k : ι → ℤ), U = hodgeMatrix W k := by
  obtain ⟨b, h_int⟩ : ∃ b : BdRPlus⁰, ∀ il : ι × ι,
      IsLocalization.IsInteger BdRPlus ((b : BdRPlus) • U.uncurry il) :=
    IsLocalization.exist_integer_multiples_of_finite BdRPlus⁰ U.uncurry
  choose W₀ hW₀ using h_int
  obtain ⟨d, u, hu⟩ : ∃ (d : ℕ) (u : BdRPlusˣ), (b : BdRPlus) = u * tPeriod ^ d :=
    eq_unit_mul_pow_irreducible (coe_ne_zero b) prime_tPeriod.irreducible
  refine ⟨of fun i l ↦ (u⁻¹ : BdRPlusˣ) * W₀ (i, l), fun _ : ι ↦ -(d : ℤ), ?_⟩
  have ht : algebraMap BdRPlus BdR tPeriod ≠ 0 := by simpa using prime_tPeriod.ne_zero
  simp [← ext_iff, hW₀, hu, tUnit, uncurry, field, hodgeMatrix, diagonal, Matrix.mul_apply,
    Algebra.smul_def]

/-- The column step of the Hodge frame: let `a` be supported where the weight is `k i`, with
`W a = t V`. Then replacing the column `i` of the identity by `a` turns `W · diag (t ^ k)` into
`W' · diag (t ^ k')`, where `W'` is `W` with the column `i` replaced by `V` and `k'` is `k`
with `k i` raised by one. -/
lemma hodgeMatrix_mul_map_updateCol {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {i : ι}
    {a : ι → PadicAlgCl p} {V : ι → BdRPlus} (h_supp : ∀ x : ι, k x = k i ∨ a x = 0)
    (hV : ∀ m : ι, (W *ᵥ (↑) ∘ a) m = tPeriod * V m) :
    hodgeMatrix W k * (updateCol 1 i a).map (↑) =
      hodgeMatrix (W.updateCol i V) (k + Pi.single i 1) := by
  ext m l
  by_cases hl : l = i
  · -- `a` is supported where `k x = k i`, so `t ^ k i` factors out of the sum.
    calc (hodgeMatrix W k * (updateCol 1 i a).map ((↑) : PadicAlgCl p → BdR)) m l
        = ∑ x, (W m x : BdR) * ((tUnit ^ k x : BdRˣ) : BdR) * a x := by
          simp [hl, hodgeMatrix, diagonal, Matrix.mul_apply]
      _ = ∑ x, ((tUnit ^ k i : BdRˣ) : BdR) * (W m x * a x) := by
          refine sum_congr rfl fun x _ ↦ ?_
          obtain h_weight | h_zero := h_supp x
          · rw [h_weight, mul_comm (W m x : BdR), mul_assoc]
          · simp [h_zero]
      _ = ((tUnit ^ k i : BdRˣ) : BdR) * ((tPeriod * V m : BdRPlus) : BdR) := by
          simp [← hV, ← IsScalarTower.algebraMap_apply, mulVec, dotProduct, mul_sum]
      _ = hodgeMatrix (W.updateCol i V) (k + Pi.single i 1) m l := by
          simp [hl, tUnit, zpow_add_one₀, prime_tPeriod.ne_zero, field, hodgeMatrix, diagonal,
            Matrix.mul_apply]
  · simp [hl, one_apply, hodgeMatrix, diagonal, Matrix.mul_apply]

/-- Let `Γ` map to `Gp p` by `j` with open image, let `F` be a filter on `Γ` with `nearOne Γ ≤ F`
(`nearOne Γ` is the pull-back along `j` of the neighbourhoods of `1`), and let `N g` be matrices
over a ring `A` that maps compatibly to ℚ̄_p and `B_dR`. An invertible matrix `U` over `B_dR` with
`N g * j(g) • U = U` for `F`-almost all `g` (with `j(g)` acting entrywise) has a Hodge frame
`IsHodgeFrame F N U Y W k`: a change of basis `Y` of determinant one over ℚ̄_p, integral and fixed
as `IsHodgeFrame` requires, turns `U` into `W · diag (t ^ k i)` with `W` invertible over `B_dR⁺` and
`k : ι → ℤ`.

A variant of the existence of bases of B_dR^+⊗T adapted to the Hodge filtration, for de Rham T. -/
lemma exists_isHodgeFrame (Γ : Type*) [Group Γ] [OverGp Γ p] {F : Filter Γ} (hF : nearOne Γ ≤ F)
    {U : Matrix ι ι BdR} {N : Γ → Matrix ι ι A} (hU : IsUnit U)
    (hU_inv : ∀ᶠ g : Γ in F, (N g).map ((↑) : A → BdR) * U.map (fun x : BdR ↦ toGp g • x) = U) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus) (k : ι → ℤ),
      IsHodgeFrame F N U Y W k := by
  -- Among all factorisations `U * Y = hodgeMatrix W k` with `Y` fixed, integral and of determinant
  -- `1`, take one with `det W` minimal for divisibility. If `θ(W)` were singular, its kernel would
  -- contain a fixed vector, and a column operation would divide `det W` by `t`.
  let S : Set (Matrix ι ι BdRPlus) :=
    {W | ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (k : ι → ℤ),
      (Y : Matrix ι ι (PadicAlgCl p)) ∈ (intQpBar p).matrix ∧
      (∀ᶠ g : Γ in F, (Y : Matrix ι ι (PadicAlgCl p)).map (toGp g) = Y) ∧
      U * (Y : Matrix ι ι (PadicAlgCl p)).map (↑) = hodgeMatrix W k}
  -- There is one with `Y = 1`.
  have h_ne : S.Nonempty := by
    obtain ⟨W₀, k₀, hU_eq⟩ := exists_eq_hodgeMatrix U
    exact ⟨W₀, 1, k₀, by simp, by simp, by simp [hU_eq]⟩
  obtain ⟨W, ⟨Y, k, Y_int, Y_fix, hUY⟩, h_min⟩ :
      ∃ W ∈ S, ∀ W' ∈ S, ¬DvdNotUnit W'.det W.det :=
    (InvImage.wf det wellFounded_dvdNotUnit).has_min S h_ne
  have h_inv : ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k := by
    rw [← hUY]
    filter_upwards [hU_inv, Y_fix] with g hg hY
    -- `g` acts entrywise, and fixes the entries of `Y`.
    have h_smul : toGp g • (U * (Y : Matrix ι ι (PadicAlgCl p)).map ((↑) : PadicAlgCl p → BdR)) =
        U.map (fun x : BdR ↦ toGp g • x) *
          ((Y : Matrix ι ι (PadicAlgCl p)).map (toGp g)).map ((↑) : PadicAlgCl p → BdR) := by
      simp [← ext_iff, Matrix.mul_apply, smul_sum]
    rw [h_smul, hY, ← mul_assoc, hg]
  have det_ne : W.det ≠ 0 := by
    intro h_zero
    apply (hU.map detMonoidHom).ne_zero
    simpa [← map_det, ← mapMatrix_apply, h_zero, hodgeMatrix] using congrArg det hUY
  refine ⟨Y, W, k, ?_, Y_fix, hUY, h_inv, Y_int⟩
  -- `W` is a unit iff `θ(det W) ≠ 0`, that is, iff `θ(W)` has zero kernel.
  suffices h_ker : LinearMap.ker (toLin' (W.map thetaBdR)) ≤ ⊥ by
    have h_det : LinearMap.det (toLin' (W.map thetaBdR)) ≠ 0 :=
      fun h_zero ↦ (LinearMap.bot_lt_ker_of_det_eq_zero h_zero).not_ge h_ker
    rw [LinearMap.det_toLin'] at h_det
    rw [isUnit_iff_isUnit_det, BdRPlus.isUnit_iff, AlgHom.map_det]
    exact h_det
  -- The kernel is stable under the twisted action (`isHodgeTateFrame_of_hodgeMatrix`), so by
  -- `le_of_hodgeTate_stable` it is zero unless it contains an algebraic, integral, fixed vector
  -- `a` with `a i = 1` for some `i` and supported where the weight is `k i`.
  have hF_nhds : nhds 1 ≤ map toGp F := (nhds_one_le_map_nearOne Γ).trans (map_mono hF)
  refine le_of_hodgeTate_stable hF_nhds (fun i : ι ↦ -k i) (LinearMap.ker (toLin' (W.map thetaBdR)))
    ⊥ (fun v (hv : W.map thetaBdR *ᵥ v = 0) ↦ ?_) ?_
  · refine h_inv.mono fun g hg ↦ ((isHodgeTateFrame_of_hodgeMatrix hg).mulVec_twist v).trans ?_
    rw [hv, smul_zero, mulVec_zero]
  intro a i a_ker (a_int : ∀ x : ι, a x ∈ intQpBar p) a_supp a_one a_fix
  -- `θ(W a) = 0` means `W a = t V` (`ker θ` is generated by `xi`, an associate of `t`); Cramer's
  -- rule gives `det W = t * det W'`, where `W'` is `W` with the column `i` replaced by `V`.
  have h_t_dvd (m : ι) : ∃ x : BdRPlus, (W *ᵥ (↑) ∘ a) m = tPeriod * x :=
    associated_xi_tPeriod.dvd'.trans <| thetaBdR_eq_zero_iff.1 <| by
      simpa [mulVec, dotProduct, toLin'_apply] using congrFun (LinearMap.mem_ker.1 a_ker) m
  choose V hV using h_t_dvd
  have h_mulVec : W *ᵥ ((↑) ∘ a) = tPeriod • V := funext hV
  have h_det : W.det = tPeriod * (W.updateCol i V).det :=
    det_eq_mul_det_updateCol_of_mulVec_eq_smul_of_apply_eq_one h_mulVec (i := i) (by simp [a_one])
  -- `W'` occurs in a factorisation: replace the column `i` of `Y` by `Y a` and `k i` by `k i + 1`.
  have h_supp (x : ι) : k x = k i ∨ a x = 0 := (a_supp x).imp_left fun h_neg ↦ neg_injective h_neg
  have h_mem : W.updateCol i V ∈ S := by
    refine ⟨⟨Y * updateCol 1 i a, by simp [← cramer_apply, a_one]⟩, k + Pi.single i 1,
      mul_mem Y_int fun x ↦ ?_, ?_, ?_⟩
    · simp [updateCol_apply, one_apply, ite_mem, a_int]
    · filter_upwards [Y_fix, eventually_all.2 a_fix] with g hY (ha : ∀ l : ι, toGp g (a l) = a l)
      simp [Matrix.map_mul, map_updateCol, hY, ha, comp_def]
    · rw [Matrix.map_mul, ← mul_assoc, hUY]
      exact hodgeMatrix_mul_map_updateCol h_supp hV
  -- This contradicts the minimality of `det W`.
  have h_dvd : DvdNotUnit (W.updateCol i V).det W.det :=
    ⟨right_ne_zero_of_mul (h_det.symm.trans_ne det_ne), tPeriod, prime_tPeriod.not_isUnit,
      h_det.trans (mul_comm _ _)⟩
  exact absurd h_dvd (h_min _ h_mem)

end HodgeFrame

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

section HodgeTateFrame

open _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι R T)

/-- The rows of the inverse of an invertible Hodge–Tate frame `P` satisfy
`P⁻¹ N = diag (χ(g) ^ (-k i)) · g(P⁻¹)`. -/
lemma inv_mul_apply_of_isHodgeTateFrame {N : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    {P : GL ι ℂ_[p]} (h_frame : IsHodgeTateFrame N P k g) (i l : ι) :
    ((P⁻¹ : GL ι ℂ_[p]) * N : Matrix ι ι ℂ_[p]) i l =
      ((cyclotomicGp g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • g • P⁻¹ i l := by
  -- Apply `mulVec_twist` to the column `l` of `P⁻¹` and multiply by `P⁻¹`.
  set Pinv : Matrix ι ι ℂ_[p] := ((P⁻¹ : GL ι ℂ_[p]) : Matrix ι ι ℂ_[p]) with hPinv
  have h_entry : (Pinv *ᵥ (P *ᵥ fun j : ι ↦
      ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • (Pinv *ᵥ col 1 l) j)) i =
      (Pinv *ᵥ (N *ᵥ (g • (P *ᵥ (Pinv *ᵥ col 1 l))))) i := by rw [h_frame.mulVec_twist]
  -- Cancel `P⁻¹ P` on the left and `P P⁻¹` on the right.
  simp only [mulVec_mulVec, hPinv, Units.inv_mul, Units.mul_inv, one_mulVec] at h_entry
  simpa [hPinv, one_apply, mulVec_apply_eq_sum] using h_entry.symm

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

omit [Algebra.IsAlgebraic ℤ_[p] R] in
/-- Let `ρ` be potentially crystalline and `δ : R → ℚ̄_p` a `ℤ_[p]`-algebra map. Then the vectors
`v : ι → B_dR` with `δ(ρ g) · (toGp g • v) = v` for `g` near `1` span `B_dR ^ ι`; here `ρ g` is
written as a matrix in the basis `e`. This is the implication 'potentially crystalline ⇒
potentially de Rham', in coordinates. -/
lemma IsPotentiallyCrystalline.top_le_span_fixed (h : IsPotentiallyCrystalline ρ)
    (δ : R →ₐ[ℤ_[p]] PadicAlgCl p) :
    ⊤ ≤ span BdR {v : ι → BdR | ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ toGp g • v = v} := by
  -- Let `L : Bmax ⊗ T → (ι → BdR)` send `b ⊗ x` to `b` times the coordinates of `x`, read in
  -- `BdR` through `δ`. It is equivariant near `1`, so it maps the fixed vectors, which span
  -- `Bmax ⊗ T` by `h`, to fixed vectors; and its image contains the standard basis.
  let coords : T →ₗ[ℤ_[p]] ι → BdR :=
    ((IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) BdR).comp δ).toLinearMap.compLeft ι ∘ₗ
      e.equivFun.toLinearMap
  let L : TensorProduct ℤ_[p] Bmax T →ₗ[Bmax] ι → BdR := liftBaseChange Bmax coords
  have h_equivariant (y : TensorProduct ℤ_[p] Bmax T) : ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ toGp g • L y =
        L (tensorAction Bmax (toGp g) (ρ g) y) := by
    induction y using TensorProduct.inductionOn with
    | tmul b x =>
      -- Near `1`, `toGp g` fixes the finitely many coordinates `δ (e.repr x i)`.
      filter_upwards [eventually_all.2 fun i ↦ eventually_nearOne_apply_eq Γ (δ (e.repr x i))]
        with g hg
      -- Written out in coordinates, the two sides are sums with equal terms.
      simp [L, coords, funext_iff, tensorAction, ← toMatrix_mulVec_repr e, mulVec_eq_sum,
        Algebra.smul_def, mul_sum, hg, Algebra.cast, mul_assoc, mul_comm, mul_left_comm]
    | add y z hy hz =>
      filter_upwards [hy, hz] with g hgy hgz
      simp only [map_add, smul_add, mulVec_add, hgy, hgz]
  have h_basis (i : ι) : L (1 ⊗ₜ e i) = Pi.basisFun BdR ι i := by
    simp [L, coords, funext_iff, Finsupp.single_apply, Pi.single_apply, eq_comm]
  refine ((eq_top_iff_forall_basis_mem (Pi.basisFun BdR ι)).2 fun i ↦ ?_).ge
  have h_mem : L (1 ⊗ₜ e i) ∈ (span Bmax (fixedPeriods ρ Bmax (nearOne Γ))).map L :=
    mem_map_of_mem (h.ge mem_top)
  rw [← h_basis, ← restrictScalars_mem Bmax]
  -- It suffices that `L` maps each fixed vector `y` to a fixed vector.
  refine (L.map_span_le _ _).2 (fun y hy ↦ subset_span (R := BdR) ?_) h_mem
  have hy_fix : ∀ᶠ g : Γ in nearOne Γ, tensorAction Bmax (toGp g) (ρ g) y = y := hy
  filter_upwards [h_equivariant y, hy_fix] with g hg hfix
  rw [hg, hfix]

end HodgeTateFrame

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period.hodgeTateMaps _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-! ### Pull-back of forms, base change and twists -/

/-- For a φ-semilinear map i: T' → T equivariant near 1, the Q̄_p-linear map f ↦ f∘i between the
spaces `New.Period.hodgeTateMaps` for u, of T at γ and T' at γ' = γ∘φ. -/
def hodgeTateMaps.pull [RingHomCompTriple φ (toRingHom γ) γ'] (i : T' →ₛₗ[φ] T)
    (hi : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', i (σ g x) = ρ g (i x)) :
    hodgeTateMaps ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps σ γ' u where
  toFun f :=
    ⟨f.val ∘ₛₗ i, fun x ↦ by
      filter_upwards [hi, f.property (i x)] with g h_equiv h_weight
      simpa [h_equiv] using h_weight⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If ρ'(g) = a(g)ρ(g) with scalars a(g) in R, and some nonzero y in C_p has γ(a(g))y = χ(g)^(−v)·g
y near 1, then the multiplicity of the jump u+v of ρ' at γ equals that of u for ρ. -/
lemma jump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g : Γ in nearOne Γ, γ (a g) * y = (χ g ^ (-v)).val • toGp g • y)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = a g • ρ g x) :
    jump ρ' γ (u + v) = jump ρ γ u := by
  -- `F ↦ y • F` maps the forms of weight `u` for `ρ` onto those of weight `u + v` for `ρ'`.
  let mul_y : (T →ₛₗ[toRingHom γ] ℂ_[p]) ≃ₗ[PadicAlgCl p] (T →ₛₗ[toRingHom γ] ℂ_[p]) :=
    (smulOfNeZero ℂ_[p] (T →ₛₗ[toRingHom γ] ℂ_[p]) y hy).restrictScalars (PadicAlgCl p)
  have h_iff (F : T →ₛₗ[toRingHom γ] ℂ_[p]) :
      y • F ∈ hodgeTateMaps ρ' γ (u + v) ↔ F ∈ hodgeTateMaps ρ γ u := by
    refine forall_congr' fun x ↦ eventually_congr (h_period.mono fun g hg ↦ ?_)
    show (y • F) (ρ' g x) = (χ g ^ (-(u + v))).val • toGp g • (y • F) x ↔
      F (ρ g x) = (χ g ^ (-u)).val • toGp g • F x
    -- With `c = χ(g) ^ (-v) • g • y ≠ 0`, the condition for `y • F` is `c` times the one for `F`.
    set c : ℂ_[p] := (χ g ^ (-v)).val • toGp g • y with hc
    have hc_ne : c ≠ 0 := by simp [hc, hy, smul_eq_zero_iff_eq]
    have h_lhs : (y • F) (ρ' g x) = c * F (ρ g x) := by
      simp [← hg, h_twist, mul_comm, mul_left_comm, mul_assoc]
    have h_rhs : (χ g ^ (-(u + v))).val • toGp g • (y • F) x =
        c * ((χ g ^ (-u)).val • toGp g • F x) :=
      calc _ = ((χ g ^ (-v)).val * (χ g ^ (-u)).val) • (toGp g • y * toGp g • F x) := by
            simp [_root_.zpow_add, smul_mul', mul_comm]
        _ = _ := (smul_mul_smul_comm _ _ _ _).symm
    rw [h_lhs, h_rhs, mul_right_inj' hc_ne]
  have h_comap : (hodgeTateMaps ρ' γ (u + v)).comap mul_y.toLinearMap = hodgeTateMaps ρ γ u :=
    ext h_iff
  exact finrank_eq ((mul_y.ofSubmodule' _).symm ≪≫ₗ ofEq _ _ h_comap)

variable [Module.Finite R T]

/-! ### Bounds, duals and cyclotomic twists -/

/-- For `toGp` with open image and T finite over R, the jump u has multiplicity zero at γ exactly
when there is no non-zero form of weight u. -/
lemma jump_eq_zero_iff : jump ρ γ u = 0 ↔ ∀ f ∈ hodgeTateMaps ρ γ u, f = 0 :=
  finrank_eq_zero.trans eq_bot_iff

/-- For `toGp` with open image and T finitely generated over R, there is a natural number a such
that every jump k of T at γ (nonzero multiplicity) satisfies −a ≤ k ≤ a. -/
lemma exists_jump_bound : ∃ a : ℕ, ∀ k : ℤ, jump ρ γ k ≠ 0 → -a ≤ k ∧ k ≤ a := by
  -- Finitely many forms `f i`, of weights `w i`, span over `ℂ_[p]` all forms that have a weight.
  obtain ⟨f, hf, h_span, -⟩ :=
    exists_fun_fin_finrank_span_eq ℂ_[p] {F | ∃ u, F ∈ hodgeTateMaps ρ γ u}
  choose w hw using hf
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ i, (w i).natAbs ≤ a := exists_le fun i ↦ (w i).natAbs
  refine ⟨a, fun k h_ne ↦ ?_⟩
  by_contra hk
  refine h_ne (jump_eq_zero_iff.2 fun F hF ↦ ?_)
  -- A form of weight `k` is spanned by the `f i` with `w i = k`; outside `[-a, a]` there are none.
  have h_mem : F ∈ span (PadicAlgCl p) (f '' {i | w i = k}) :=
    mem_span_same_weight hw hF (h_span.ge (subset_span ⟨k, hF⟩))
  have h_ne_weight (i) : w i ≠ k := by grind [ha i]
  simpa [h_ne_weight] using h_mem

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

omit [Module.Finite R T] [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] in
/-- Let Γ be a group with an open-image map to Gal(Q̄_p/Q_p), and let ρ, ρ' be representations of Γ
on an R-module T, where R is a ℤ_p-algebra. Suppose ρ' is the twist of ρ by
the c-th power of the p-adic cyclotomic character χ pulled back to Γ, that is, ρ' g x = χ(g)^c • ρ g
x. Then for every ℤ_p-algebra map γ : R → ℂ_p, the multiplicity `jump ρ' γ (u - c)` of the
Hodge–Tate jump u − c of ρ' at γ equals the multiplicity `jump ρ γ u` of the jump u of ρ. -/
lemma jump_twist_cyclotomicGp (c : ℤ)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = (χ g ^ c).val • ρ g x) :
    jump ρ' γ (u - c) = jump ρ γ u := by
  -- The case `y = 1`, `a g = χ(g) ^ c` of `jump_twist_of_period`: the cyclotomic character needs no
  -- period.
  rw [sub_eq_add_neg]
  exact jump_twist_of_period (fun g ↦ (χ g ^ c).val • (1 : R)) one_ne_zero
    (.of_forall fun g ↦ by simp) fun g x ↦ by rw [smul_one_smul, h_twist g x]

end

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]} [Module.Finite R T]
  [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] [IsDomain R] [Fintype κ]
  {S : ι → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R (S i)]
  {τ : ∀ i : ι, Representation R Γ (S i)} (h_potCrys : ∀ i : ι, IsPotentiallyCrystalline (τ i))
  (e : Basis κ R' T') {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (toRingHom (δ i)) γ']
  (f : ∀ i : ι, T' →ₛₗ[φ] S i)
  (h_equiv : ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', f i (σ g x) = τ i g (f i x))
  (h_indep :
    LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i : ι, Fin (finrank R (S i))) ↦
      δ l.fst ((finBasis R (S l.fst)).coord l.snd (f l.fst (e a))))

/-! ### Modules that map to a family S_i -/

include h_indep in
omit [Algebra.IsAlgebraic ℤ_[p] R] [∀ i, Module ℤ_[p] (S i)] [∀ i, IsScalarTower ℤ_[p] R (S i)] in
/-- Under the independence hypothesis `h_indep`, for any bases b_i of the δ_i-semilinear forms on
S_i, the pull-backs b_{i,y} ∘ f_i span over ℂ_p all γ'-semilinear forms on T'. -/
lemma top_le_span_pullback {m : ι → Type _}
    (b : ∀ i : ι, Basis (m i) ℂ_[p] (S i →ₛₗ[toRingHom (δ i)] ℂ_[p])) :
    ⊤ ≤ span ℂ_[p] (Set.range fun y : Sigma m ↦ b y.fst y.snd ∘ₛₗ f y.fst) := by
  set W : Submodule ℂ_[p] (T' →ₛₗ[(γ' : R' →+* ℂ_[p])] ℂ_[p]) :=
    span ℂ_[p] (Set.range fun y : Sigma m ↦ b y.fst y.snd ∘ₛₗ f y.fst)
  -- Every form on `S i` is a combination of the `b i y`, so its pull-back lies in `W`.
  have h_pull (i : ι) (F : S i →ₛₗ[toRingHom (δ i)] ℂ_[p]) : F ∘ₛₗ f i ∈ W :=
    mapsTo_span (f := id.compl₂ (f i)) (by aesop) ((b i).mem_span F)
  -- Read forms on `T'` as vectors of values on `e`. By `h_indep` the pull-backs of the coordinate
  -- forms give vectors that span `κ → ℂ_[p]`.
  have h_top : ⊤ ≤ W.map (evalOnBasis e).toLinearMap := by
    rw [← span_flip_eq_top_iff_linearIndependent.2 h_indep, span_le, Set.range_subset_iff]
    rintro ⟨i, l⟩
    -- The pull-back of the coordinate form `l` of `S i`, read in `ℂ_[p]` through `δ i`.
    exact ⟨_, h_pull i ((δ i).toSemilinearMap.comp ((finBasis R (S i)).coord l)), rfl⟩
  exact (map_le_map_iff_of_injective (evalOnBasis e).injective ⊤ W).1 (le_top.trans h_top)

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R]
  (f : ∀ i : ι, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

/-! ### Restriction of scalars from R to ℤ_p -/

/-- For Z_p-linear maps f_i: T' → S_i and a pair (i, k) in ι × κ, the map f_i regarded as semilinear
along the structure map Z_p → R; it does not depend on k. -/
def asSemilinear (i : ι × κ) : T' →ₛₗ[algebraMap ℤ_[p] R] S i.fst := ⟨f i.fst, by simp⟩

/-- Composing the structure map ℤ_p → R with γ gives the structure map ℤ_p → ℂ_p. -/
instance instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions : RingHomCompTriple (algebraMap (ℤ_[p]) R) (toRingHom γ) (toRingHom (ofId ℤ_[p] ℂ_[p])) :=
  ⟨by simp⟩

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.AdelicRepresentation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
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

/-! ## The space 𝒮(V) and its operators -/

/-! ## Laws of the Weil representation -/

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x y : n → 𝔸 E) (f f' : 𝒮 V)

/-- The operator norm of `ω g` is at most the norm of the vacuum times `|Δ g|`. -/
lemma norm_omega_le : ‖V.ω g‖ ≤ ‖V.vacElem‖ * ‖weilMultiplier g‖ :=
  norm_weilRep_le adelicAction g

end New.Space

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

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.Heisenberg.IsVacuum

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Fock.WeightedNorms
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {v}

/-! ### Functionals, polynomial vectors and integrals -/

/-! ### Approximation by polynomial vectors -/

/-! ### The Weil representation -/

/-- The Weil operator of `u` as an integral: `realWeil u v` is `realMultiplier u` times
`∫ v(y) realHeisenbergOp (u y) vacVector dy`. This is the definition of the Weil representation. -/
lemma realWeil_eq_integral (u : USign ε) (v : fockSpace ε) :
    realWeil u v = realMultiplier u • ∫ y : ι → ℂ,
      v y • realHeisenbergOp ((u : Matrix ι ι ℂ) *ᵥ y) (vacVector : fockSpace ε)
        ∂normalizedVolume ι := by
  rw [realWeil, weilRep]
  rfl

/-- The Weil representation of `u` multiplies the `N`-th moment `fockMoment N v` = ∫ (1 + ‖y‖)ᴺ
|v(y)| dy in [0, ∞] (sup norm ‖y‖, Lebesgue measure divided by π^|ι|) by at most
`‖realMultiplier u‖` (the scalar factor of the Weil operator) times `(1 + ‖u‖)ᴺ` times the moment of
the vacuum. Here `u : USign ε` acts through its matrix `(u : Matrix ι ι ℂ)`, and `‖u‖` is the
operator norm, for the sup norms, of the matrix of `u`. -/
lemma fockMoment_realWeil_le (u : USign ε) :
    fockMoment N (realWeil u v) ≤
      ‖realMultiplier u‖ₑ *
        ((1 + ‖(u : Matrix ι ι ℂ)‖ₑ) ^ N * fockMoment N (vacVector : fockSpace ε) *
          fockMoment N v) := by
  -- Write `realWeil u v` as `realMultiplier u` times the integral of
  -- `v y • realHeisenbergOp (u y) vacVector`, and bound each translate of the vacuum.
  have h_point (y : ι → ℂ) :
      fockMoment N (realHeisenbergOp ((u : Matrix ι ι ℂ) *ᵥ y) (vacVector : fockSpace ε)) ≤
        (1 + ‖(u : Matrix ι ι ℂ)‖ₑ) ^ N * fockMoment N (vacVector : fockSpace ε) *
          (1 + ‖y‖ₑ) ^ N := by
    calc
      _ ≤ (1 + ‖(u : Matrix ι ι ℂ) *ᵥ y‖ₑ) ^ N * fockMoment N (vacVector : fockSpace ε) :=
        fockMoment_realHeisenbergOp_le N vacVector _
      _ ≤ _ := by grw [one_add_enorm_mulVec_le, mul_pow, mul_right_comm]
  calc
    fockMoment N (realWeil u v) = ‖realMultiplier u‖ₑ * fockMoment N
        (∫ y, v y • realHeisenbergOp ((u : Matrix ι ι ℂ) *ᵥ y) (vacVector : fockSpace ε)
          ∂normalizedVolume ι) := by rw [realWeil_eq_integral, fockMoment_smul]
    _ ≤ ‖realMultiplier u‖ₑ * ∫⁻ y, fockMoment N
        (v y • realHeisenbergOp ((u : Matrix ι ι ℂ) *ᵥ y) (vacVector : fockSpace ε))
          ∂normalizedVolume ι := by
      grw [fockMoment_integral_le]
    _ ≤ _ := by grw [lintegral_fockMoment_smul_le h_point]

end New.Fock

/-!
## Bounds for functionals controlled by short differences

The hypothesis: ℓ is a bounded functional whose values are controlled by its differences under
Heisenberg translations `New.Fock.realHeisenbergOp` of size at most t.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.FockSections
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Space.discreteTopology_Gamma _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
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

section MixedFockModel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.New.Exchange

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ε' : ι' → ℤˣ)
  (ε : ι → ℤˣ) (p : Type*) [Fintype p] [DecidableEq p]

variable {ε' ε p} (h : MixedModel ε' ε p)

/-- Rapid decay in a mixed model: for all `N`, `M` there is a finite `C` with
`(1 + ‖a‖) ^ M * fockMoment N (slice a v) ≤ C * fockMoment (N + M) v` for all `a` and `v`. -/
lemma MixedModel.exists_fockMoment_slice_le (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : p → ℂ) (v : fockSpace ε'),
      (1 + ‖a‖ₑ) ^ M * fockMoment N (h.slice a v) ≤ C * fockMoment (N + M) v := by
  -- Expand `v` into translates `realHeisenbergOp y vacVector` and split
  -- `y = L A y + I W y + K B y`. Up to a phase, `h.slice a (realHeisenbergOp y vacVector)` is
  -- `exp (-|a + A y|²)` times the translate of the small vacuum by `W y`. The Gaussian turns the
  -- weight `(1 + ‖a‖) ^ M` into a multiple of `(1 + ‖A y‖) ^ M`.
  obtain ⟨A, W, B, h_span⟩ := h.exists_decomp
  obtain ⟨cA, hcA, hA⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ y : ι' → ℂ, 1 + ‖A *ᵥ y‖ₑ ≤ c * (1 + ‖y‖ₑ) :=
    ⟨_, by simp, one_add_enorm_mulVec_le A⟩
  obtain ⟨cW, hcW, hW⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ y : ι' → ℂ, 1 + ‖W *ᵥ y‖ₑ ≤ c * (1 + ‖y‖ₑ) :=
    ⟨_, by simp, one_add_enorm_mulVec_le W⟩
  have h_gauss (a b : p → ℂ) :
      (1 + ‖a‖ₑ) ^ M * ‖(-(star (a + b) ⬝ᵥ (a + b))).exp‖ₑ ≤
        .ofReal (.exp (M ^ 2)) * (1 + ‖b‖ₑ) ^ M := by
    have h_tri : 1 + ‖a‖ ≤ (‖a + b‖ + 1) * (1 + ‖b‖) := by
      nlinarith [norm_le_add_norm_add a b, norm_nonneg (a + b), norm_nonneg b]
    -- `exp (-|x|²) ≤ exp (-|x|² / 2) = realVac x`, and `pow_mul_realVac_le` turns `h_tri` into
    -- `(1 + ‖a‖) ^ M * ‖realVac (a + b)‖ ≤ exp (M ^ 2) * (1 + ‖b‖) ^ M`.
    have h_half : ‖(-(star (a + b) ⬝ᵥ (a + b))).exp‖ ≤ ‖realVac (a + b)‖ := by
      -- (`↓` applies the norm identity before the default simp lemmas)
      simp [realVac, Complex.norm_exp, ↓star_dotProduct_self_eq_norm_sq, neg_div, sq,
        mul_self_nonneg]
    grw [← ofReal_norm (Complex.exp _), h_half]
    simpa (disch := bound) [ENNReal.ofReal_add] using
      ofReal_le_ofReal (pow_mul_realVac_le M h_tri (by positivity) (by positivity))
  set C : ℝ≥0∞ :=
    .ofReal (.exp (M ^ 2)) * cA ^ M * (cW ^ N * fockMoment N (vacVector : fockSpace ε))
  have h_transl (a : p → ℂ) (y : ι' → ℂ) :
      (1 + ‖a‖ₑ) ^ M * fockMoment N (h.slice a (realHeisenbergOp y vacVector)) ≤
        C * (1 + ‖y‖ₑ) ^ (N + M) := by
    calc
      _ = (1 + ‖a‖ₑ) ^ M * ‖(-(star (a + A *ᵥ y) ⬝ᵥ (a + A *ᵥ y))).exp‖ₑ *
          fockMoment N (realHeisenbergOp (W *ᵥ y) (vacVector : fockSpace ε)) := by
        conv_lhs => rw [← h_span y, slice_realHeisenbergOp, slice_vac, map_smul]
        simp [fockMoment_smul, mul_assoc, ← ofReal_norm, Heisenberg.norm_eq_one]
      _ ≤ .ofReal (.exp (M ^ 2)) * (cA * (1 + ‖y‖ₑ)) ^ M *
          ((cW * (1 + ‖y‖ₑ)) ^ N * fockMoment N (vacVector : fockSpace ε)) := by
        grw [h_gauss, fockMoment_realHeisenbergOp_le, hA, hW]
      _ = _ := by simp only [C, mul_pow, pow_add, mul_assoc, mul_comm, mul_left_comm]
  refine ⟨C, ?_, fun a v ↦ ?_⟩
  · simp [C, isSchwartzVector_vacVector N, mul_eq_top, hcA, hcW]
  · -- Integrate `h_transl` against `v`, with the finite non-zero weight moved to the right.
    obtain ⟨h_ne_zero, h_ne_top⟩ : (1 + ‖a‖ₑ) ^ M ≠ 0 ∧ (1 + ‖a‖ₑ) ^ M ≠ ⊤ := by simp
    rw [mul_le_iff_le_inv h_ne_zero h_ne_top, ← mul_assoc, isVacuum_realVac.map_eq_integral]
    refine (fockMoment_integral_le N).trans (lintegral_fockMoment_smul_le fun y ↦ ?_)
    grw [mul_assoc, ← mul_le_iff_le_inv h_ne_zero h_ne_top, h_transl]

/-- In a mixed model, each value of a Schwartz vector (one with all moments finite) is a Schwartz
vector. -/
lemma MixedModel.isSchwartzVector_slice (a : p → ℂ) {v : fockSpace ε'} (hv : IsSchwartzVector v) :
    IsSchwartzVector (h.slice a v) := fun N ↦ by
  obtain ⟨C, hC, h_le⟩ := h.exists_fockMoment_slice_le N 0
  have h_bound : fockMoment N (h.slice a v) ≤ C * fockMoment N v := by simpa using h_le a v
  exact ne_top_of_le_ne_top (mul_ne_top hC (hv N)) h_bound

end MixedFockModel

/-! ## Rapid sections with prescribed values -/

section RapidSections

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.ContinuousLinearMap _root_.Real _root_.Complex _root_.Function.Complex _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.Matrix.Norms.Elementwise _root_.ContDiff _root_.GRHReadable.Continuous _root_.Continuous _root_.Real.Continuous _root_.ENNReal

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {p : Type} [Fintype p] [DecidableEq p] (h : MixedModel ε' ε p)

/-- Let `τ` be smooth with compact support on `ℂ ^ p`, let `u x` be elements of the unitary group
`USign ε` of the signature `ε` whose matrices depend smoothly on `x`, and let `ξ` be a Schwartz
vector of the small Fock space. Then some Schwartz vector `Φ` of the large Fock space has the value
`τ x • realWeil (u x) ξ` at every `x` in the mixed model `h`. -/
lemma MixedModel.exists_isSchwartzVector_slice_eq {τ : (p → ℂ) → ℂ} (hτ : ContDiff ℝ ∞ τ)
    (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → USign ε}
    (hu : ContDiff ℝ ∞ fun x : p → ℂ ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)) {ξ : fockSpace ε}
    (hξ : IsSchwartzVector ξ) :
    ∃ Φ : fockSpace ε', IsSchwartzVector Φ ∧ ∀ x : p → ℂ, h.slice x Φ = τ x • realWeil (u x) ξ := by
  -- `realWeil (u x) ξ` is a superposition, with density `ξ y`, of the coherent states
  -- `realHeisenbergOp (u x y) vacVector`. The slice at `x` of `G y x` is the `y`-part of
  -- `τ x • realWeil (u x) ξ`; take `Φ = ∬ realHeisenbergOp (k b) (Ĝ y b) db dy`, with `Ĝ y` the
  -- Fourier transform of `G y`. Fourier inversion gives the slices of `Φ`; non-stationary phase
  -- bounds its moments.
  set S : (p → ℂ) → Matrix ι ι ℂ := fun x ↦ ((u x : GL ι ℂ) : Matrix ι ι ℂ)
  -- `k b = K (-π i b)`: its Heisenberg operator multiplies slices by the Fourier character of `b`.
  let k : EuclideanSpace ℂ p →L[ℂ] WithLp ⊤ (ι' → ℂ) :=
    ((-π * Complex.I) • h.K.toLpLin 2 ⊤).toContinuousLinearMap
  -- `d x` is `τ x` times the multiplier of `realWeil (u x)`, over the Gaussian of `slice_vac`.
  let d (x : EuclideanSpace ℂ p) : ℂ :=
    τ x * (star (principalMinor (S x) (ε · = -1)) * cexp (star x ⬝ᵥ x))
  have d_supp : HasCompactSupport d := (hτ_supp.comp_homeomorph (PiLp.homeomorph ..)).mul_right
  have d_smooth : ContDiff ℝ ∞ d := by
    simp [d, principalMinor, dotProduct, det_apply, toSquareBlockProp]
    fun_prop
  -- `A x y = I (S x y)`.
  let A (x : EuclideanSpace ℂ p) : (ι → ℂ) →L[ℝ] ι' → ℂ :=
    (mulVecBilin ℝ ℝ).toContinuousBilinearMap (h.I * S x.ofLp)
  have A_smooth : ContDiff ℝ ∞ A := by fun_prop
  let G (y : ι → ℂ) (x : EuclideanSpace ℂ p) : fockSpace ε' :=
    d x • ξ y • realHeisenbergOp (A x y) vacVector
  have G_int (y : ι → ℂ) : Integrable (G y) :=
    integrable_of_hasCompactSupport (by fun_prop) d_supp.smul_right
  let Ĝ (y : ι → ℂ) : EuclideanSpace ℂ p → fockSpace ε' := FourierTransform.fourier (G y)
  have Ĝ_meas : StronglyMeasurable (uncurry Ĝ) := by
    simp only [uncurry_def, Ĝ, fourier_eq]
    exact .integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))
  let F (z : (ι → ℂ) × EuclideanSpace ℂ p) : fockSpace ε' := realHeisenbergOp (k z.2) (Ĝ z.1 z.2)
  have h_mom (N : ℕ) : ∫⁻ z, fockMoment N (F z) ∂(normalizedVolume ι).prod volume ≠ ⊤ :=
    lintegral_fockMoment_realHeisenbergOp_fourier_ne_top d_smooth d_supp A_smooth hξ k N
  -- Finite integrated moments make `F` integrable, with integral a Schwartz vector.
  obtain ⟨F_int, F_rap⟩ := isSchwartzVector_integral (F := F) (by fun_prop) h_mom
  refine ⟨∫ z, F z ∂(normalizedVolume ι).prod volume, F_rap, fun x ↦ ?_⟩
  -- `realHeisenbergOp (k b)` multiplies the slice at `x` by the character of Fourier inversion.
  have h_inv (y : ι → ℂ) (hy : Integrable fun b ↦ F (y, b)) :
      ∫ b, h.slice x (F (y, b)) = h.slice x (G y (.toLp 2 x)) := by
    have Ĝ_int : Integrable (Ĝ y) :=
      hy.mono (by fun_prop) (.of_forall fun b ↦ by simp [F, Rep.norm_map])
    let χ (b : EuclideanSpace ℂ p) : Circle := fourierChar (inner ℝ b (.toLp 2 x))
    have h_slice_heisOp_K (c : p → ℂ) (v : fockSpace ε') :
        h.slice x (realHeisenbergOp (h.K *ᵥ c) v) =
          (realHeisenberg 1).β (x + x) c • h.slice x v := by
      simpa [two_mul] using h.slice_realHeisenbergOp x 0 0 c v
    calc
      _ = ∫ b, h.slice x (χ b • Ĝ y b) := by
        congr 1 with b : 1
        -- `k b = K (-π i b)`, and the bicharacter at `(x + x, -π i b)` is the Fourier character
        -- `χ b`: both are `exp (π i ∑ₖ (xₖ b̄ₖ + x̄ₖ bₖ))`.
        have h_kb : (k b).ofLp = h.K *ᵥ ((-↑π * Complex.I) • b.ofLp) := by
          simp [k, ← mulVec_smul, mulVec_neg]
        simp only [F, χ, h_kb, h_slice_heisOp_K, Circle.smul_def, map_smul,
          realHeisenberg_β_eq_fourierChar]
      _ = h.slice x (∫ b, χ b • Ĝ y b) := (h.slice x).integral_comp_comm
        (Ĝ_int.mono (by fun_prop) (.of_forall fun b ↦ by simp))
      _ = _ := by rw [← fourierInv_eq, fourierInv_fourier_eq (by fun_prop) (G_int y) Ĝ_int]
  rw [← integral_comp_comm _ F_int, integral_prod _ (by fun_prop),
    integral_congr_ae (F_int.prod_right_ae.mono h_inv)]
  have h_slice_heisOp_I (w : ι → ℂ) (v : fockSpace ε') :
      h.slice x (realHeisenbergOp (h.I *ᵥ w) v) = realHeisenbergOp w (h.slice x v) := by
    simpa using h.slice_realHeisenbergOp x 0 w 0 v
  -- `realWeil (u x) ξ` is by definition `∫ ξ y • realHeisenbergOp (S x y) vacVector` times the
  -- conjugate principal minor of `S x`; the factor `exp |x|²` of `d` cancels the Gaussian of
  -- `slice_vac`.
  simp [G, d, A, ← integral_smul, weilRep, Rep.integrated_apply, h_slice_heisOp_I, h.slice_vac,
    smul_smul, ← mulVec_mulVec, mul_assoc, Complex.exp_neg, mul_left_comm]
  rfl

end RapidSections

end New.Fock
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- The six blocks of an integral frame have entries in `O`, and each block of the dual basis
is a left inverse of its own block of the basis and vanishes on the other two. -/
structure IntegralFrame.BlockRelations (A : IntegralFrame F m n p) : Prop where
  /-- The block `dualL` has entries in `O`. -/
  isIntMatrix_dualL : IsIntMatrix O A.dualL
  /-- The block `dualI` has entries in `O`. -/
  isIntMatrix_dualI : IsIntMatrix O A.dualI
  /-- The block `K` has entries in `O`. -/
  isIntMatrix_K : IsIntMatrix O A.K
  /-- The block `L` has entries in `O`. -/
  isIntMatrix_L : IsIntMatrix O A.L
  /-- The block `dualK` has entries in `O`. -/
  isIntMatrix_dualK : IsIntMatrix O A.dualK
  /-- The block `I` has entries in `O`. -/
  isIntMatrix_I : IsIntMatrix O A.I
  /-- `dualK` is a left inverse of `K`. -/
  dualK_mul_K : A.dualK * A.K = 1
  /-- The rows of `dualI` vanish on the columns of `K`. -/
  dualI_mul_K : A.dualI * A.K = 0
  /-- The rows of `dualL` vanish on the columns of `K`. -/
  dualL_mul_K : A.dualL * A.K = 0
  /-- The rows of `dualK` vanish on the columns of `I`. -/
  dualK_mul_I : A.dualK * A.I = 0
  /-- `dualI` is a left inverse of `I`. -/
  dualI_mul_I : A.dualI * A.I = 1
  /-- The rows of `dualL` vanish on the columns of `I`. -/
  dualL_mul_I : A.dualL * A.I = 0
  /-- The rows of `dualK` vanish on the columns of `L`. -/
  dualK_mul_L : A.dualK * A.L = 0
  /-- The rows of `dualI` vanish on the columns of `L`. -/
  dualI_mul_L : A.dualI * A.L = 0
  /-- `dualL` is a left inverse of `L`. -/
  dualL_mul_L : A.dualL * A.L = 1

/-- The relations `New.Exchange.IntegralFrame.BlockRelations` hold in every integral frame: its six
blocks have entries in `O`, and each block of the dual basis is a left inverse of its own block
of the basis and vanishes on the other two. They are read off block by block from
`A.isIntMatrix_and_mul_eq_one`. -/
lemma IntegralFrame.blockRelations (A : IntegralFrame F m n p) : A.BlockRelations := by
  obtain ⟨hP_int, hQ_int, -, hQP⟩ := A.isIntMatrix_and_mul_eq_one
  -- the nine products are the blocks of `Q * P = 1`
  have h_entry (i j : p ⊕ n ⊕ p) :
      (fromRows A.dualK (fromRows A.dualI A.dualL) * fromCols A.K (fromCols A.I A.L)) i j =
        if i = j then 1 else 0 := by rw [hQP, one_apply]
  exact
    { isIntMatrix_dualL := fun i j ↦ hQ_int (.inr (.inr i)) j
      isIntMatrix_dualI := fun i j ↦ hQ_int (.inr (.inl i)) j
      isIntMatrix_K := fun i j ↦ hP_int i (.inl j)
      isIntMatrix_L := fun i j ↦ hP_int i (.inr (.inr j))
      isIntMatrix_dualK := fun i j ↦ hQ_int (.inl i) j
      isIntMatrix_I := fun i j ↦ hP_int i (.inr (.inl j))
      dualK_mul_K := ext fun i j ↦ by simpa [Matrix.one_apply] using h_entry (.inl i) (.inl j)
      dualI_mul_K := ext fun i j ↦ by simpa using h_entry (.inr (.inl i)) (.inl j)
      dualL_mul_K := ext fun i j ↦ by simpa using h_entry (.inr (.inr i)) (.inl j)
      dualK_mul_I := ext fun i j ↦ by simpa using h_entry (.inl i) (.inr (.inl j))
      dualI_mul_I := ext fun i j ↦ by
           simpa [Matrix.one_apply] using h_entry (.inr (.inl i)) (.inr (.inl j))
      dualL_mul_I := ext fun i j ↦ by simpa using h_entry (.inr (.inr i)) (.inr (.inl j))
      dualK_mul_L := ext fun i j ↦ by simpa using h_entry (.inl i) (.inr (.inr j))
      dualI_mul_L := ext fun i j ↦ by simpa using h_entry (.inr (.inl i)) (.inr (.inr j))
      dualL_mul_L := ext fun i j ↦ by
           simpa [Matrix.one_apply] using h_entry (.inr (.inr i)) (.inr (.inr j)) }

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/

/-- For x and y in O, `invOnUnits χ (x y) = invOnUnits χ x * invOnUnits χ y`. -/
lemma New.invOnUnits_mul {F : Type} [V : SemilocalField F] {χ : MulChar F ℂ} {x y : F}
    (hx : x ∈ V.O) (hy : y ∈ V.O) :
    invOnUnits χ (x * y) = invOnUnits χ x * invOnUnits χ y := by
  classical
  -- A product in `O` is a unit of `O` exactly when both factors are.
  have h_unit : IsIntegralUnit (x * y) ↔ IsIntegralUnit x ∧ IsIntegralUnit y := by
    simpa [← isIntegralUnit_iff_isUnit] using
      (IsUnit.mul_iff (x := (⟨x, hx⟩ : V.O)) (y := ⟨y, hy⟩))
  simp only [invOnUnits, h_unit, map_mul, mul_inv, ite_zero_mul_ite_zero]
end GRHReadable
end


