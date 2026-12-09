-- Prove2me | Definitions.hex_7a.hex_e0.Def_GRHReadableT003
-- name    : GRHReadableT003
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:13:07.562414+00:00
-- url     : https://prove2.me/theorems/7ae0024d-6b91-56bf-8212-9badc225e85c
-- title:
--   Definitions bundle GRHReadableT003 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 187 declarations of that development: 31 definitions, 6 inductive types or structures, 7 instances, 142 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.Exchange.matrixFourier`, `GRHReadable.New.GridPath`, `GRHReadable.New.GridPath.append`, `GRHReadable.New.GridPath.column`, `GRHReadable.New.GridPath.row`, `GRHReadable.New.GridPath.squares`, `GRHReadable.New.IsIdempotentKernel`, `GRHReadable.New.IsPolar`, `GRHReadable.New.IsVoid`, `GRHReadable.New.KeepsLine`, `GRHReadable.New.LeFibreMeasure`, `GRHReadable.New.LineRelation`, `GRHReadable.New.OddPart.IsStickelbergerBound`, `GRHReadable.New.Period.nsmulRange`, `GRHReadable.New.SiegelWeil.qPochhammer`, `GRHReadable.New.TensorChain`, `GRHReadable.New.TensorChain.lift`, `GRHReadable.New.TensorChain.liftInPairs`, `GRHReadable.New.TensorChain.map`, `GRHReadable.New.TensorChain.ofPairs`, `GRHReadable.New.TensorChain.pure`, `GRHReadable.New.TwoGridPath`, `GRHReadable.New.TwoGridPath.first`, `GRHReadable.New.TwoGridPath.last`, `GRHReadable.New.Variety.frobPow`, `GRHReadable.New.Variety.genericSchur`, `GRHReadable.New.Variety.rootCoeffEval`, `GRHReadable.New.compUpTo`, `GRHReadable.New.cosetProdEquiv`, `GRHReadable.New.degreeSlab`, `GRHReadable.New.detOneSubPerm`, `GRHReadable.New.heckePolyCoeff`, `GRHReadable.New.padTuple`, `GRHReadable.New.permStep`, `GRHReadable.New.pieriCone`, `GRHReadable.New.positiveStepSet`, `GRHReadable.New.traceIdentityMultipliers`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.QuotientMeasure.Basic`, `Lib.Adelic.QuotientMeasure.IwasawaUnfolding`, `Lib.Adelic.QuotientMeasure.MovingTheQuotient`, `Lib.Adelic.TraceFormula.LineCount`, `Lib.Adelic.TraceFormula.LineDeterminant`, `Lib.Analytic.EntireLFunction`, `Lib.Analytic.ZeroSymmetry`, `Lib.Cyclotomic.Voronoi`, `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Algebra.SeriesCongruences`, `Lib.General.Analysis.FiniteFourier`, `Lib.General.Analysis.FourierTransforms`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Combinatorics`, `Lib.General.Geometry.DenseComplexPoints`, `Lib.General.Geometry.ProjectiveSpace`, `Lib.General.Groups.IndexOfProduct`, `Lib.General.LinearAlgebra.Eigenvalues`, `Lib.General.LinearAlgebra.TensorChains`, `Lib.General.Measure.FibreMeasure`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Measure.IntegralOperators`, `Lib.General.NumberTheory.EmbeddingsAndDifferent`, `Lib.General.NumberTheory.FrobeniusOrbits`, `Lib.General.NumberTheory.ImaginaryQuadraticField`, `Lib.Shimura.AbelianScheme.Basic`, `Lib.SiegelWeil.Tower.PrincipalIdeles`, `Lib.Speed`, `New.Determinant.AuxiliaryForms.GridPaths`, `New.UpperBound.ElementaryDivisors.FrobeniusFactors`, `New.UpperBound.ElementaryDivisors.PieriCone`, `New.UpperBound.ElementaryDivisors.RootLemma`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT010`, `GRHReadableT011` and `GRHReadableT012`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib

section
-- module Solutions.GRHReadable.Lib.Speed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Speed settings

The three settings of this file make instance search and `simp` faster in all files of the
development. They add no axiom, and no proof relies on them: with this file emptied, the other files
still compile, more slowly.
-/

-- Instance search tries these instances late (the default priority is 1000). Tried early,
-- they start long searches that fail.
attribute [instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass  
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral

-- These lemmas leave the default `simp` set of every importing file. They match very many terms
-- and then fail on a side condition. Tagging a lemma in both directions erases both, and, unlike
-- `attribute [-simp]`, the effect passes to importers. The reversed tags last one command only,
-- so the warning about their head symbols does not apply.
set_option warning.simp.varHead false in
attribute [simp ←, simp] Matrix.conjTranspose_eq_transpose_of_trivial MonoidHom.CompTriple.comp_eq
  LinearMap.identityMapOfZeroModuleIsZero LowerAdjoint.closure_le_closed_iff_le smul_left_cancel_iff
  PartialOrder.mkOfAddGroupCone_le_iff mul_cancel_left_mem_nonZeroDivisors IsAddKleinFour.card_four'
  MeasureTheory.lintegral_of_isEmpty PartialOrder.mkOfGroupCone_le_iff Nat.card_eq_zero_of_infinite
  IsRegular.smul_eq_zero_iff_right
  Unitary.star_mul_self_of_mem Representation.isTrivial_def inv_mul_cancel_of_invertible bot_eq_one'
  EmbeddingLike.map_eq_one_iff Submodule.smul_coe_torsionBy Valuation.IsUniformizer.val star_trivial
  SetLike.GradeZero.coe_ofNat Associates.coe_unit_eq_one inv_mul_cancel_comm_assoc nsmul_eq_zero_iff
  SetLike.GradeZero.coe_mul RingHomCompTriple.comp_eq Finset.Ioc_eq_empty_of_le Finset.univ_eq_empty
  IsRegular.smul_right_inj IsAddKleinFour.card_four RootPairing.indexNeg_neg BooleanRing.mul_add_mul
  Submodule.smul_mem_iff' IsKleinFour.card_four' Nat.sub_eq_zero_of_le IsUnit.inv_mul_cancel
  IsUnit.mul_inv_cancel GroupWithZero.dvd_iff Ring.inverse_non_unit ciSup_of_not_bddAbove tsum_empty
  inv_mul_cancel_comm mul_inv_cancel_comm Set.iInter_of_empty CharP.cast_eq_zero IsEmpty.exists_iff
  IsMin.finsetIio_eq Set.Icc_eq_empty RCLike.star_def map_one_eq_zero inf_of_le_right inf_of_le_left
  FunLike.coe_mul Nat.card_unique map_inv_eq_map map_neg_eq_map nhds_discrete smul_left_inj norm_map
  RKHS.coe_smul tsum_comp_neg Nat.sub_self conj_trivial bot_eq_zero'

/-- A synonym of `IsEmpty` about which `simp` knows nothing. -/
def New.IsVoid : Sort* → Prop := IsEmpty
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IdempotentKernel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fubini and convolution lemmas; idempotent kernels

General lemmas of measure and integration, and the notion of an idempotent kernel on a group.

* `New.IsBoundedMeasurable`: a strongly measurable function whose norm is bounded by a constant.
* `MeasureTheory.MeasurePreserving.integral_integral_comp`: Fubini's theorem along a
  measure-preserving map from a product; `MeasureTheory.MeasurePreserving.fubini` adds the
  integrability on the product.
* `New.integrable_integral_skew_product`, `New.integral_integral_skew_product`: Fubini's theorem
  after a substitution that preserves the measure on the space where it acts;
  `New.integral_skew_product` is the conjunction of the two.
* `New.integral_smul_integral_swap`, `New.integral_smul_integral_eq_integral_conv_smul`: the
  integral `∫ x, k x • ∫ g, α g • F (j x * g)`, for `g` in a group, in the opposite order and as a
  pairing with a convolution; `New.integral_conv` is the conjunction of the two.
* `New.IsIdempotentKernel`: a continuous integrable function `e` on a group with
  `e g⁻¹ = conj (e g)`, `e 1 ≠ 0` and `∫ e z * e ((z * x)⁻¹ * y) dz = e x⁻¹ / e 1 * e y`; in
  particular `e * e = e` (`New.IsIdempotentKernel.convolution_self`).

## Relation to the literature

The results of this file are standard. The lemmas on iterated integrals and on convolution on a
group are forms of Fubini's theorem, and `New.sq_lintegral_le` is the Cauchy–Schwarz inequality for
lower integrals, deduced from Hölder's inequality.
-/

open _root_.MeasureTheory _root_.ENNReal _root_.ComplexConjugate

namespace New

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

/-- Cauchy–Schwarz inequality for lower integrals of functions with values in `[0, ∞]`: if `f`,
`g` are almost everywhere measurable and `h² ≤ f g` pointwise, then `(∫ h)² ≤ ∫ f * ∫ g`. -/
lemma sq_lintegral_le {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_sq : ∀ x : Z, h x ^ 2 ≤ f x * g x) :
    lintegral μ h ^ 2 ≤ lintegral μ f * lintegral μ g := by
  -- Hölder's inequality with exponents `1/2 + 1/2 = 1`, applied to `h ≤ f ^ (1/2) * g ^ (1/2)`.
  have h_sq_iff (a b c : ℝ≥0∞) : a ^ 2 ≤ b * c ↔ a ≤ b ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹ := by
    simp [← mul_rpow_of_nonneg, le_rpow_inv_iff]
  rw [h_sq_iff]
  calc lintegral μ h ≤ ∫⁻ x : Z, f x ^ (2 : ℝ)⁻¹ * g x ^ (2 : ℝ)⁻¹ ∂μ :=
        lintegral_mono fun x : Z ↦ (h_sq_iff (h x) (f x) (g x)).mp (h_sq x)
    _ ≤ lintegral μ f ^ (2 : ℝ)⁻¹ * lintegral μ g ^ (2 : ℝ)⁻¹ :=
      lintegral_mul_norm_pow_le hf hg (by simp) (by simp) (by norm_num)

variable [SFinite μ] [SFinite ν]

/-- Let `μ`, `ν` be s-finite, `T` jointly measurable with each `T k` preserving `μ`, and `f`
integrable for `ν × μ`. Then `g ↦ ∫ f (k, T k g) dν(k)` is `μ`-integrable. -/
lemma integrable_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ := by
  have h_preserving :
      MeasurePreserving (fun p : W × Z ↦ (p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hT (.of_forall hT_map)
  exact (h_preserving.integrable_comp_of_integrable hf).integral_prod_right

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G] {e : G → ℂ}

/-- The function `e` is a continuous integrable idempotent kernel on the group `G`: `e g⁻¹` is the
conjugate of `e g`, `e 1 ≠ 0`, and `∫ e z * e (x⁻¹ z⁻¹ y) dz = e x⁻¹ * e y / e 1`, the integral
being against `volume` on `G`. -/
structure IsIdempotentKernel (e : G → ℂ) where
  /-- `e` is continuous. -/
  continuous : Continuous e
  /-- `e` is integrable. -/
  integrable : Integrable e
  /-- The value of `e` at `g⁻¹` is the complex conjugate of its value at `g`. -/
  apply_inv (g : G) : e g⁻¹ = conj (e g)
  /-- `e` does not vanish at the identity. -/
  apply_one_ne_zero : e 1 ≠ 0
  /-- With `δ_x` the point mass at `x`, the convolution `e * δ_x * e` is `e x⁻¹ / e 1` times `e`. -/
  convolution_eq (x y : G) : ∫ z : G, e z * e ((z * x)⁻¹ * y) = e x⁻¹ / e 1 * e y

/-- Let `e : G → ℂ` be an idempotent kernel on the group `G` (`IsIdempotentKernel`): it is
continuous and integrable for `volume`, `e g⁻¹` is the conjugate of `e g`, `e 1 ≠ 0`, and
`∫ e z * e ((z * x)⁻¹ * y) dz = e x⁻¹ * e y / e 1` for all `x`, `y`. Then for every `y`,
`∫ e z * e (z⁻¹ * y) dz = e y`, that is `e * e = e`; this is the defining identity at `x = 1`. -/
lemma IsIdempotentKernel.convolution_self (h : IsIdempotentKernel e) (y : G) :
    ∫ z : G, e z * e (z⁻¹ * y) = e y := by
  simpa [h.apply_one_ne_zero] using h.convolution_eq 1 y

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.Basic
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means

A group `H` with a measure `ν` acts on a measure space `(X, μ)`. Integration over `H \ X` is done on
`X` itself. A cutoff (`New.IsCutoff ν β`) is a measurable `β : X → [0, ∞]` with
`∫ β (h • x) dν(h) = 1` for every `x`. For a discrete subgroup `Γ` of a group `G` with counting
measure, and a Haar measure `μ` on `G`, `Γ.quotMeasure μ` integrates over `Γ \ G`, and its total
mass is the covolume of `Γ`.

## Main definitions and results

* `New.orbitMeasure`: the measure `β μ` on `X`, for the chosen weight `β = New.chosenCutoff ν`. It
  is meant for `H`-invariant integrands, and for actions where a cutoff exists (`New.HasCutoff`);
  then `β` is a cutoff (`New.isCutoff_chosenCutoff`).
* `New.IsCutoff.measurePreserving`, `New.measurePreserving_orbitMeasure`: the map `(x, h) ↦ h • x`
  carries `(β μ) × ν` to `μ`; the other results on unfolding follow from this and Fubini's theorem.
* `New.identDistrib_orbitMeasure_of_unfold`, `New.identDistrib_orbitMeasure`: invariant functions
  have the same distribution for every measure that unfolds to `μ`. So the choice of cutoff does not
  matter when `ν` is inversion invariant and `μ` is invariant, both s-finite.
* `New.integral_quotMeasure_tsum`: `∫_{Γ\G} ∑_γ f(γ g) = ∫_G f`.
* `New.isMulRightInvariant_of_finite_covolume`: a group with a discrete subgroup of finite covolume
  is unimodular.
* `New.quotMean_tsum_eq_integral`: the mean of `x ↦ ∑ γ, F (γ + x)` is `∫ F dμ` divided by the
  covolume.

## Relation to the literature

Known result: Invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
Here the quotient integral is integration against a measurable weight of total mass one on each
orbit, so no orbit space or section is needed to define it; existence is proved for proper actions
and for discrete subgroups. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310 (as
cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical form, N. Bourbaki,
Intégration VII, 1963.
-/

/-!
## Cutoff weights and the quotient measure

* `Subgroup.IsCocompact`: every element of `G` has a translate by the subgroup in a fixed compact
  set.

The definitions have additive versions, except `Subgroup.FixesLeft`.
-/

/-!
## Independence of the cutoff and unfolding

* `New.lintegral_orbitMeasure_lintegral`: unfolding for lower integrals,
  `∫_{H\X} ∫_H f(h • x) = ∫_X f`.
-/

/-!
## Existence of cutoffs and unfolding a sum over a discrete subgroup

* `New.hasCutoff_of_proper`: a proper action on a σ-compact Hausdorff space has a cutoff.
* `New.hasCutoff_count`: a discrete subgroup `Γ` acting on `G` by left translation has a cutoff.
-/

section CutoffExistence

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.ENNReal

namespace New

variable {I H X G : Type*} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

/-! ### Counting measure and sums of weights -/

lemma measurePreserving_count (e : I ≃ H) : MeasurePreserving e count count := by
  -- Push the sum of Dirac measures forward term by term and reindex it along `e`.
  refine ⟨.of_discrete, (Measure.map_sum .of_discrete).trans ?_⟩
  simp [count, ← Function.comp_def]

/-- If nonnegative weights `f x` in `[0, ∞]` sum to one, the sum of their multiples of a complex
number `z` is `z`. -/
lemma tsum_toReal_smul_of_tsum_eq_one {I : Type*} {f : I → ℝ≥0∞} (h : ∑' x : I, f x = 1) (z : ℂ) :
    ∑' x : I, (f x).toReal • z = z := by
  -- Each `f x` is finite, so `toReal` and the cast to `ℂ` commute with the sum.
  have h_fin (x : I) : f x ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top (by simp [h]) x
  have h_real : ∑' x : I, (f x).toReal = 1 := by
    rw [← tsum_toReal_eq h_fin, h, toReal_one]
  simp [tsum_mul_right, ← Complex.ofReal_tsum, h_real]

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

/-! ### Existence of cutoffs -/

/-! ### Cosets of a subgroup and subgroups of discrete subgroups -/

/-- For a subgroup `N` of `G`, the bijection `(G ⧸ N) × N ≃ G` sending `(q, u)` to `u * r⁻¹`,
where `r = q.out` is the chosen representative of the left coset `q`. The elements `r⁻¹`
represent the right cosets of `N`. -/
noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G where
  toFun := fun (q, u) ↦ u * q.out⁻¹
  invFun γ :=
    -- with `q` the coset of `γ⁻¹`, the element `γ * q.out` lies in `N`
    (↑γ⁻¹, ⟨γ⁻¹⁻¹ * (↑γ⁻¹ : G ⧸ N).out, QuotientGroup.eq.1 (↑γ⁻¹ : G ⧸ N).out_eq.symm⟩)
  left_inv x := by aesop
  right_inv x := by aesop

instance instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions : DiscreteTopology (Γ.subgroupOf N) :=
  have h_cont : Continuous (Subtype.val : N → G) := continuous_subtype_val
  .preimage_of_continuous_injective Γ.carrier h_cont Subtype.val_injective

instance instDiscreteTopologySubtypeMemSubgroupMin_solutions : DiscreteTopology ↥(Γ ⊓ N) :=
  .of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) (by simp)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

/-- A closed set `N` in a locally compact space is locally compact, as a subspace. -/
instance locallyCompactSpace_of_isClosed [hN : IsClosed (X := X) N] : LocallyCompactSpace N :=
  hN.locallyCompactSpace
/-! ### Discrete subgroups of a locally compact group -/

end New

end CutoffExistence

/-!
## Transport along equivariant measure preserving maps

Integrals over a quotient `H \ X` are integrals against the measure `New.orbitMeasure ν μ`, which is
`μ` weighted by a chosen cutoff. It depends on that choice, so only invariant functions have a well
defined distribution; results are stated with `IdentDistrib`.

* `New.identDistrib_orbitMeasure_comp`: change of variables along an equivariant measure preserving
  map.
-/

/-!
## Unimodularity and finite covolume of cocompact discrete subgroups

* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite covolume.
-/

section Unimodular

open _root_.MeasureTheory _root_.Set _root_.Measure _root_.MeasureTheory.Measure _root_.NeZero

namespace New

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

instance instIsInvInvariantOfIsMulRightInvariant_solutions [IsMulRightInvariant μ] : IsInvInvariant μ := by
  -- `μ.inv` and `μ` are left invariant, so both are multiples of the Haar measure normalized on
  -- `K = K₀ ∪ K₀⁻¹`; the factors agree because `K` is symmetric.
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  let K : TopologicalSpace.PositiveCompacts G := K₀ ⊔ K₀.map _ continuous_inv (isOpenMap_inv G)
  have h_mass : μ.inv K = μ K := by simp [K, union_comm]
  constructor
  calc
    μ.inv = μ.inv K • haarMeasure K := haarMeasure_unique _ K
    _ = μ K • haarMeasure K := by rw [h_mass]
    _ = μ := (haarMeasure_unique μ K).symm

variable (μ)

omit [T2Space G] in
/-- If the left Haar measure `μ` is also right invariant, every s-finite right invariant measure
is `d • μ` for some `d` in `[0, ∞]`. -/
lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν : Measure G} [SFinite ν]
    (_hν : ν.IsMulRightInvariant) :
    ∃ d : ENNReal, ν = d • μ := by
  -- Compare the left invariant measures `ν.inv` and `(μ V)⁻¹ • μ`, for a set `V` of finite positive
  -- measure, by `measure_mul_lintegral_eq`.
  obtain ⟨V, hV_meas, -, hV_pos, hV_fin⟩ :
      ∃ V : Set G, MeasurableSet V ∧ V ⊆ univ ∧ 0 < μ V ∧ μ V < ⊤ :=
    μ.exists_subset_measure_lt_top .univ (NeZero.pos _)
  refine ⟨ν.inv V * (μ V)⁻¹, Eq.symm ?_⟩
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_compare : ν.inv V * ∫⁻ y : G, f y ∂(μ V)⁻¹ • μ =
      ∫⁻ x : G, ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) * f x⁻¹ ∂ν.inv :=
    measure_mul_lintegral_eq ν.inv ((μ V)⁻¹ • μ) hV_meas f hf
  -- Right invariance of `μ` makes the weight one.
  have h_weight (x : G) : ((μ V)⁻¹ • μ) ((· * x) ⁻¹' V) = 1 := by
    simp [ENNReal.inv_mul_cancel hV_pos.ne' hV_fin.ne]
  -- The two inversions cancel.
  simpa [h_weight, mul_assoc, measurableEmbedding_inv.lintegral_map, inv_def] using h_compare

end New

end Unimodular
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.IwasawaUnfolding
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding over orbits and integration in Iwasawa coordinates

This file proves integration formulas on a quotient `Γ \ G` by a discrete subgroup `Γ`. An integral
over `Γ \ G` of a sum over translates is unfolded to an integral over the quotient by the subgroup
that keeps a block, in particular by the stabiliser of a point. Integrals of functions invariant
under a closed subgroup `N` are then written in Iwasawa coordinates `G = N · i(M) · K`.

* `Γ.quotMeasure μ`: the measure on `G` that integrates left `Γ`-invariant functions over `Γ \ G`.
* `N.FixesLeft F`: `F (γ * g) = F g` for all `γ ∈ N` and `g ∈ G`.

## Main definitions and results

* `New.integral_tsum_eq_integral_tsum_block`: the integral over `Γ \ G` of the sum over all
  translates of a block `C` is the integral over `S \ G` of the sum over `C`, where `S` is the
  group that keeps `C`. `New.integral_tsum_block` adds integrability and termwise integration.
* `New.integral_tsum_orbit_eq_integral_stabilizer`: the case of one orbit, with `S` the image of the
  stabiliser of a point.
* `New.lintegral_iwasawa`: `dn dm dk` in the coordinates `i m * n * k` is a multiple of Haar
  measure.
* `New.integral_quotMeasure_iwasawa`: the integral over `Γ \ G` of a function `F` invariant under
  `N` and `Γ` is a nonzero constant times the integral of `w m * F (i m * k)`, where conjugation by
  `i m` scales the Haar measure of `N` by `w m`.

## Relation to the literature

Known result: The unfolding trick and the integration formula in Iwasawa coordinates on a quotient
by a discrete subgroup. Weil's formula for invariant integration on a quotient is in
`Lib.Adelic.QuotientMeasure.Basic`.
-/

/-!
## Unfolding a sum over an orbit

The unfolding trick for sums over a countable set `Y` with an action of a group `Λ`, which `i`
identifies with a discrete subgroup `Γ` of `G`. The summands `k y : G → ℂ` are measurable and
equivariant: `k (γ • y) (i γ * x) = k y x`.
-/

section OrbitUnfolding

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.MulAction _root_.ProbabilityTheory _root_.ENNReal _root_.Set

open scoped _root_.Classical in
/-- Let `i` be injective, and let `γ` carry a point of `C` into `C` exactly when `i γ` lies in the
subgroup `S` of the range of `i`. If `β` has sum `1` over each `S`-orbit in `G`, then the sum of
`β (i γ * x)` over the `γ` that carry `y` into `C` is `1`, provided that there is such a `γ`. -/
lemma New.tsum_cutoff_smul_mem_eq_one {Λ G Y : Type*} [Group Λ] [Group G] [MulAction Λ Y]
    {i : Λ →* G} (hi : Function.Injective i) {S : Subgroup G} (hS : S ≤ i.range) {C : Set Y}
    (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S) {β : G → ℝ≥0∞}
    (hβ_one : ∀ x : G, ∑' s : S, β (s * x) = 1) {y : Y} {γ₀ : Λ} (hγ₀ : γ₀ • y ∈ C) (x : G) :
    ∑' γ : Λ, (if γ • y ∈ C then β (i γ * x) else 0) = 1 := by
  -- The point `(γ * γ₀) • y` lies in `C` exactly when `i γ ∈ S`.
  let b : G → ℝ≥0∞ := (S : Set G).indicator fun g ↦ β (g * (i γ₀ * x))
  calc ∑' γ : Λ, (if γ • y ∈ C then β (i γ * x) else 0)
    _ = ∑' γ : Λ, (if (γ * γ₀) • y ∈ C then β (i (γ * γ₀) * x) else 0) :=
        ((Equiv.mulRight γ₀).tsum_eq _).symm
    _ = ∑' γ : Λ, b (i γ) := by simp [b, indicator, mul_smul, mul_assoc, hC _ _ hγ₀]
    _ = ∑' g : G, b g := hi.tsum_eq fun g hg ↦ hS (support_indicator_subset hg)
    _ = ∑' s : S, β (s * (i γ₀ * x)) := (tsum_subtype (S : Set G) _).symm
    _ = 1 := hβ_one (i γ₀ * x)

/-- If the `k y` are measurable and `∑ ‖k y‖` has finite integral for `ν`, then `(x, y) ↦ k y x` is
integrable for the product of `ν` with the counting measure. -/
lemma New.integrable_prod_count_of_lintegral_lt_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] {ν : Measure X} {k : Y → X → ℂ}
    (hk_meas : ∀ y : Y, Measurable (k y)) (h_fin : ∫⁻ x : X, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞) :
    Integrable (fun p : X × Y ↦ k p.2 p.1) (ν.prod count) := by
  have h_meas : Measurable fun p : X × Y ↦ k p.2 p.1 := measurable_from_prod_countable_left hk_meas
  refine ⟨h_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ h_meas.enorm.aemeasurable]
  simpa only [lintegral_count] using h_fin

variable {Λ G Y : Type*} [Group Λ] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MulAction Λ Y] [Countable Y] {i : Λ →* G}

omit [Group G] [TopologicalSpace G] in
/-- If the `k y` are almost everywhere strongly measurable and `∑ ‖k y‖` has finite integral, then
the integrals of the `k y` sum to the integral of `∑ k y`. -/
lemma New.hasSum_integral_of_lintegral_tsum_lt_top {k : Y → G → ℂ} {ν : Measure G}
    (h_fin : ∫⁻ x : G, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞)
    (h_meas : ∀ y : Y, AEStronglyMeasurable (k y) ν := by fun_prop) :
    HasSum (fun y : Y ↦ ∫ x : G, k y x ∂ν) (∫ x : G, ∑' y : Y, k y x ∂ν) := by
  rw [lintegral_tsum (by fun_prop)] at h_fin
  rw [integral_tsum h_meas h_fin.ne]
  have h_le : ∑' y : Y, ‖∫ x, k y x ∂ν‖ₑ ≤ ∑' y : Y, ∫⁻ x, ‖k y x‖ₑ ∂ν :=
    ENNReal.tsum_le_tsum fun y ↦ enorm_integral_le_lintegral_enorm (k y)
  exact (Summable.of_enorm (h_le.trans_lt h_fin).ne).hasSum

open scoped _root_.Classical in
omit [MeasurableSpace G] [Countable Y] in
/-- Let `i` map `Λ` isomorphically onto `Γ`, let `γ` carry a point of `C` into `C` exactly when
`i γ` lies in the subgroup `S` of `Γ`, and let `D` be the union of the translates of `C`. If `β` has
sum `1` over each `S`-orbit in `G`, then the sum of `β (i γ * x)` over the `γ` that carry `y` into
`C` is `1` if `y ∈ D` and `0` otherwise. -/
lemma New.tsum_cutoff_smul_mem_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {C D : Set Y} (hS : S ≤ Γ)
    (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S) (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C)
    {β : G → ℝ≥0∞} (hβ_one : ∀ x : G, ∑' s : S, β (s * x) = 1) (y : Y) (x : G) :
    ∑' γ : Λ, (if γ • y ∈ C then β (i γ * x) else 0) = if y ∈ D then 1 else 0 := by
  subst hΓ
  split_ifs with hy
  · obtain ⟨γ₀, hγ₀⟩ := (hD y).1 hy
    exact tsum_cutoff_smul_mem_eq_one hi hS hC hβ_one hγ₀ x
  · simp [not_exists.1 (mt (hD y).2 hy)]

end OrbitUnfolding

/-!
## Iwasawa integration formula

Integration in Iwasawa coordinates on a unimodular group `G = N · i(M) · K`, with `N` closed, `K`
compact and `i : M →* G` continuous. It is used for constant terms along a unipotent radical `N`.
-/

section IwasawaIntegration

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.NeZero _root_.ProbabilityTheory _root_.Function

/-- Let `J f x` be measurable in `x`, and let `J f x₀` be obtained from `J f y` by a finite nonzero
factor that depends on `y` only. Then this factor can be absorbed into a measurable weight: for
measurable `β` there is a measurable `g` with `g y * J f y = β y * J f x₀`. -/
lemma New.exists_measurable_mul_eq_of_scale {X : Type*} [MeasurableSpace X]
    {J : (X → ℝ≥0∞) → X → ℝ≥0∞} {x₀ : X} (hJ : ∀ f : X → ℝ≥0∞, Measurable f → Measurable (J f))
    (h_scale : ∀ y : X, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      ∀ f : X → ℝ≥0∞, Measurable f → r * J f y = J f x₀)
    {β : X → ℝ≥0∞} (hβ : Measurable β) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧
      ∀ (y : X) (f : X → ℝ≥0∞), Measurable f → g y * J f y = β y * J f x₀ := by
  by_cases! h_const : ∀ (y : X) (f : X → ℝ≥0∞), Measurable f → J f y = J f x₀
  · exact ⟨β, hβ, fun y f hf ↦ by rw [h_const y f hf]⟩
  -- Otherwise some `J f` is everywhere finite and nonzero; the factor at `x` is `J f x₀ / J f x`.
  obtain ⟨y₀, f, hf, h_ne⟩ := h_const
  obtain ⟨r, hr_zero, hr_top, hr⟩ := h_scale y₀
  have h_zero : J f x₀ ≠ 0 := fun h ↦ h_ne (by simpa [h, hr_zero] using hr f hf)
  have h_top : J f x₀ ≠ ∞ := fun h ↦
    h_ne (by simpa [h, hr_zero, hr_top, mul_eq_top] using hr f hf)
  refine ⟨fun x ↦ β x * (J f x₀ / J f x), hβ.mul (measurable_const.div (hJ f hf)),
    fun x φ hφ ↦ ?_⟩
  obtain ⟨s, hs_zero, -, hs⟩ := h_scale x
  have hx_zero : J f x ≠ 0 := fun h ↦ h_zero (by rw [← hs f hf, h, mul_zero])
  have hx_top : J f x ≠ ∞ := fun h ↦ h_top (by rw [← hs f hf, h, mul_top hs_zero])
  have h_div : J f x₀ / J f x = s := by
    rw [← hs f hf, ENNReal.mul_div_cancel_right hx_zero hx_top]
  simp only [h_div, mul_assoc, hs φ hφ]

/-- A function that is integrable for `∞ • q` vanishes `q`-almost everywhere. -/
lemma New.ae_eq_zero_of_integrable_top_smul {X : Type*} [MeasurableSpace X] {q : Measure X}
    {F : X → ℂ} (h_int : Integrable F (∞ • q)) : F =ᵐ[q] 0 := by
  have hF : AEStronglyMeasurable F q :=
    h_int.aestronglyMeasurable.mono_ac (absolutelyContinuous_smul top_ne_zero)
  have h_lt : ∞ * ∫⁻ x, ‖F x‖ₑ ∂q < ∞ := by
    simpa [HasFiniteIntegral] using h_int.hasFiniteIntegral
  have h_norm : ∫⁻ x, ‖F x‖ₑ ∂q = 0 := by simpa [mul_lt_top_iff] using h_lt
  filter_upwards [(lintegral_eq_zero_iff' hF.enorm).1 h_norm] with x hx using by simpa using hx

/-- Division of an integral formula by a factor `c ∈ (0, ∞]` of the measure. For finite nonzero `V`
there is `a ≠ 0` such that, if `F` is measurable and integrable for `c • q` with integral `V * I`,
then `F` is integrable for `q` with integral `a * I`. -/
lemma New.exists_integral_eq_mul_of_smul_measure {X : Type*} [MeasurableSpace X] (q : Measure X)
    {c V : ℝ≥0∞} (hc : c ≠ 0) (hV_zero : V ≠ 0) (hV_top : V ≠ ∞) :
    ∃ a ≠ (0 : ℝ), ∀ (F : X → ℂ) (I : ℂ), Measurable F → Integrable F (c • q) →
      ∫ x : X, F x ∂(c • q) = V.toReal * I → Integrable F q ∧ ∫ x : X, F x ∂q = a * I := by
  have hV : V.toReal ≠ 0 := toReal_ne_zero.2 ⟨hV_zero, hV_top⟩
  rcases eq_or_ne c ∞ with rfl | hc_top
  · -- For `c = ∞`, integrability forces `F = 0` almost everywhere, and both sides vanish.
    refine ⟨1, one_ne_zero, fun F I _ h_int h_eq ↦ ?_⟩
    have hF_zero : F =ᵐ[q] 0 := ae_eq_zero_of_integrable_top_smul h_int
    obtain rfl : I = 0 := by simpa [hV] using h_eq
    exact ⟨(integrable_zero X ℂ q).congr hF_zero.symm, by simp [integral_eq_zero_of_ae hF_zero]⟩
  · have hc_real : c.toReal ≠ 0 := toReal_ne_zero.2 ⟨hc, hc_top⟩
    refine ⟨V.toReal / c.toReal, div_ne_zero hV hc_real,
      fun F I _ h_int h_eq ↦ ⟨(integrable_smul_measure hc hc_top).1 h_int, ?_⟩⟩
    rw [integral_smul_measure, Complex.real_smul] at h_eq
    simp [div_mul_eq_mul_div, ← h_eq, hc_real]

/-- Let `i a` lie in `N` only for `a = 1`, let `δ` be injective, and let `Γ` contain every `i (δ d)`
and lie in the union of the `N · i (δ d)⁻¹`. Then every element of `Γ` is uniquely `i (δ d) * γ`
with `γ ∈ Γ ∩ N`. -/
lemma New.exists_equiv_prod_subgroupOf {G M D : Type*} [Group G] [Group M] {N Γ : Subgroup G}
    {i : M →* G} (h_triv : ∀ a : M, i a ∈ N → a = 1) {δ : D → M} (hδ : δ.Injective)
    (hδ_mem : ∀ d : D, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d : D, g * i (δ d) ∈ N) :
    ∃ e : D × Γ.subgroupOf N ≃ Γ,
      ∀ (d : D) (γ : Γ.subgroupOf N), (e (d, γ) : G) = i (δ d) * (γ : N) := by
  let φ (p : D × Γ.subgroupOf N) : Γ :=
    ⟨i (δ p.1) * (p.2 : N), mul_mem (hδ_mem p.1) (Subgroup.mem_subgroupOf.1 p.2.property)⟩
  refine ⟨.ofBijective φ ⟨?_, fun g ↦ ?_⟩, fun d γ ↦ rfl⟩
  · rintro ⟨d, γ⟩ ⟨d', γ'⟩ h
    have h_eq : i (δ d) * (γ : N) = i (δ d') * (γ' : N) := congrArg Subtype.val h
    have h_mem : i ((δ d)⁻¹ * δ d') ∈ N := by
      simpa [QuotientGroup.eq] using congrArg (QuotientGroup.mk : G → G ⧸ N) h_eq
    obtain rfl : d = d' := hδ (inv_mul_eq_one.1 (h_triv _ h_mem))
    simpa using h_eq
  · obtain ⟨d, h_mem⟩ : ∃ d : D, (g : G)⁻¹ * i (δ d) ∈ N := hΓ _ (inv_mem g.property)
    let γ : Γ.subgroupOf N :=
      ⟨⟨(g : G)⁻¹ * i (δ d), h_mem⟩, mul_mem (inv_mem g.property) (hδ_mem d)⟩
    exact ⟨(d, γ⁻¹), by simp [φ, γ]⟩

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (w : M → ℝ) [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
  (ν : Measure M) [IsHaarMeasure ν]
  {N K Γ : Subgroup G} [IsMulRightInvariant ν] [CompactSpace K]
  (κ : Measure K) [IsHaarMeasure κ]
  {lam : Measure N} [IsHaarMeasure lam] (i : M →* G)

omit [PolishSpace G] [IsMulRightInvariant ν] [CompactSpace K] in
/-- Suppose that conjugation by `i m` multiplies integrals over `N` by `w m`. The integral of
`g ((i a * u)⁻¹ * (x * l))` over `K × M × N` is the same for `x = n * i m * k` as for `x = 1`. -/
lemma New.lintegral_iwasawa_inv_mul_translate
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {g : G → ℝ≥0∞} (hg : Measurable g) (n : N) (m : M) (k : K) :
    ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (n * i m * k * l)) ∂lam ∂ν ∂κ =
      ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν ∂κ := by
  -- Move `(i a)⁻¹` past `u⁻¹` to absorb `n` into `u`; then absorb `m` into `a` and `k` into `l`.
  have h_absorb (a : M) (z : G) :
      ∫⁻ u : N, g ((i a * u)⁻¹ * (n * z)) ∂lam = ∫⁻ u : N, g ((i a * u)⁻¹ * z) ∂lam := by
    have h_move (y : G) : ∫⁻ u : N, g ((i a * u)⁻¹ * y) ∂lam =
        ENNReal.ofReal (w a) * ∫⁻ u : N, g ((i a)⁻¹ * ((u : G)⁻¹ * y)) ∂lam := by
      simpa [mul_assoc] using h_conj a (fun x ↦ g ((i a)⁻¹ * (x⁻¹ * y))) (by fun_prop)
    rw [h_move, h_move, ← lintegral_mul_left_eq_self _ n]
    simp [mul_assoc]
  calc
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (i m * (k * l))) ∂lam ∂ν ∂κ := by
      simp only [mul_assoc, h_absorb]
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (k * l)) ∂lam ∂ν ∂κ := by
      refine lintegral_congr fun l ↦ ?_
      rw [← lintegral_mul_left_eq_self _ m]
      simp [mul_assoc]
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν ∂κ :=
      lintegral_mul_left_eq_self (fun l : K ↦ ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν) k

end IwasawaIntegration
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.QuotientMeasure.MovingTheQuotient
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moving a quotient from one variable to another

Let `Λ → R` be a homomorphism from a countable group to a subgroup `R` of a group `G`, and let `F`
on `R × G` be invariant under the diagonal action of `Λ`. The integral of `F` over
`Λ \ (R × G)` may be computed as an integral over `R × (Λ \ G)` or over `(Λ \ R) × G`
(`New.integral_cutoff_swap`).

Notions from other files:
* `New.orbitMeasure ν μ`: the measure `μ` weighted by a chosen cutoff; it computes integrals over
  the quotient.

## Relation to the literature

A consequence of a known result: the integral over a quotient does not depend on the cutoff. See
`Lib.Adelic.QuotientMeasure.Basic`.
-/

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure

namespace New

/-- If `a` is integrable on a subgroup `R` of `G` and `e` is integrable on `G` for a left invariant
measure, then `(s, x) ↦ a s * e (g * s⁻¹ * x)` is integrable on `R × G`. -/
lemma integrable_mul_comp_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {ν : Measure R} [SFinite ν] {a : R → ℂ} (ha : Integrable a ν) {e : G → ℂ}
    (he : Integrable e μ) (g : G) :
    Integrable (fun p : R × G ↦ a p.1 * e (g * (p.1 : G)⁻¹ * p.2)) (ν.prod μ) := by
  -- The shear `(s, x) ↦ (s, g * s⁻¹ * x)` preserves the product measure.
  have h_shear : MeasurePreserving (fun p : R × G ↦ (p.1, g * (p.1 : G)⁻¹ * p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun (s : R) (x : G) ↦ g * (s : G)⁻¹ * x)
      (by fun_prop) (.of_forall fun s ↦ map_mul_left_eq_self μ (g * (s : G)⁻¹))
  exact h_shear.integrable_comp_of_integrable (ha.mul_prod he)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineCount
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lines and hyperplanes over a field

This file describes the stabilisers in `GL_n` of the line of a basis vector `e_i` and of the
complementary coordinate hyperplane. Over a finite field it counts the linear forms with value `1`
at `e_i`, and those with value `1` both at `e_i` and at a vector off its line. It shows that `0`
is a simple root of the characteristic polynomial of a matrix of block shape `(0 ∗; 0 g')`
with `g'` invertible.

Notions from other files:
* `parabolic lev`: the subgroup of `GL_n` of the matrices `g` with `g a b = 0` whenever
  `lev b < lev a`. The two stabilisers use level functions with values in `Prop`, ordered by
  implication.

## Relation to the literature

Standard linear algebra.
-/

namespace New

open _root_.Matrix _root_.Finset

/-! ### Stabilisers and counts -/

attribute [local instance] Prop.linearOrder

section Field

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {g h : GL n F}

/-- In the order of propositions by implication, `p < q` says that `q` holds and `p` does not. -/
lemma prop_lt_iff_not_and {p q : Prop} : p < q ↔ ¬p ∧ q := by
  simp only [lt_iff_le_not_ge, le_Prop_eq]
  tauto

end Field

/-! ### Matrices that keep a line -/

section Shape

open _root_.Polynomial

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {M N : Matrix n n F}

/-- The matrix `M` has the block shape `(∗ ∗; 0 g')` with `g'` invertible, where the first block is
the index `i`. -/
structure KeepsLine (i : n) (M : Matrix n n F) : Prop where
  /-- The `i`-th column vanishes off the diagonal. -/
  col_eq_zero : ∀ j ≠ i, M j i = 0
  /-- The block on the other indices is invertible. -/
  block_det_ne_zero : (M.toSquareBlockProp (· ≠ i)).det ≠ 0

end Shape

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineDeterminant
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Traces on the range of an idempotent from traces of a raising operator

Let `T⁺`, `T⁻` be adjoint operators on a finite-dimensional inner product space with
`T⁺ * T⁻ = d • (1 + c • e)`, where `d, c > 0`, `e` is idempotent and `A` commutes with `T⁺` and
`T⁻`. The traces of the `A ^ l * T⁺ ^ i`, `l, i ≥ 1`, determine the trace of `A` on the range of `e`
(`LineRelation.trace_mul_mean_eq`): on the generalised eigenspace of `A` for each non-zero
eigenvalue they give the eigenvalues of `T⁺`, hence the dimension and
`|det T⁺| ^ 2 = d ^ dim * (1 + c) ^ rank e`.

The first section collects what traces determine on generalised eigenspaces; in particular the
traces of all powers of an operator determine its characteristic polynomial
(`charpoly_eq_of_trace_pow_eq`).
-/

open _root_.Module _root_.LinearMap _root_.Polynomial _root_.InnerProductSpace

noncomputable section

namespace New

variable {B B' : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
variable {d c : ℝ}

/-- The line relations among operators `T⁺ = Tp`, `T⁻ = Tm`, `e` and `A`: `T⁻` is the adjoint of
`T⁺`, `e` is idempotent, `T⁺ T⁻ = d (1 + c e)` with `c, d > 0`, and `A` commutes with `T⁺` and
`T⁻`. They are meant for the stabiliser of a line in `GL_n(𝒪)`, `𝒪` a local ring with residue
field of order `q`: there `e` is the mean over `GL_n(𝒪)` (whence `mean` in the names of the
lemmas), `d = q ^ (n - 2)` and `c = q ^ n - 1`. -/
structure LineRelation (d c : ℝ) (A Tp Tm e : End ℂ B) : Prop where
  /-- The constant `d` is positive. -/
  d_pos : 0 < d
  /-- The constant `c` is positive. -/
  c_pos : 0 < c
  /-- `e` is idempotent. -/
  idem : IsIdempotentElem e
  /-- `T⁻` is the adjoint of `T⁺`. -/
  adjoint : ∀ x y : B, ⟪Tp x, y⟫_ℂ = ⟪x, Tm y⟫_ℂ
  /-- `T⁺ T⁻ = d (1 + c e)`. -/
  mul_eq : Tp * Tm = (d : ℂ) • (1 + (c : ℂ) • e)
  /-- `A` commutes with `T⁺`. -/
  commute_plus : Commute A Tp
  /-- `A` commutes with `T⁻`. -/
  commute_minus : Commute A Tm

namespace LineRelation

variable {A Tp Tm e : End ℂ B} {A' Tp' Tm' e' : End ℂ B'}

lemma mean_eq (h : LineRelation d c A Tp Tm e) :
    e = (c : ℂ)⁻¹ • ((d : ℂ)⁻¹ • (Tp * Tm) - 1) := by
  rw [h.mul_eq, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h.d_pos.ne'), add_sub_cancel_left,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h.c_pos.ne')]

/-- Under the line relations, `A` commutes with `e`, which is a polynomial in `T⁺ T⁻`. -/
lemma commute_mean (h : LineRelation d c A Tp Tm e) : Commute A e := by
  rw [h.mean_eq]
  exact (((h.commute_plus.mul_right h.commute_minus).smul_right _).sub_right
    (.one_right A)).smul_right _

/-- Under the line relations, a subspace that is stable under `T⁺` and `T⁻` is stable under `e`,
as `e` is a linear combination of `T⁺ T⁻` and the identity. -/
lemma mapsTo_mean (h : LineRelation d c A Tp Tm e) {H : Submodule ℂ B}
    (h_plus : ∀ x ∈ H, Tp x ∈ H) (h_minus : ∀ x ∈ H, Tm x ∈ H) : ∀ x ∈ H, e x ∈ H := by
  intro x hx
  simpa [h.mean_eq] using H.smul_mem _ (H.sub_mem (H.smul_mem _ (h_plus _ (h_minus x hx))) hx)

end LineRelation

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.EmbeddingsAndDifferent
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Embeddings, differents and the maximal real subfield of a CM field

The file collects general lemmas on differents and root discriminants of number fields. It then
compares a CM field `E` with its maximal real subfield E⁺ (`maximalRealSubfield E`), covering the
trace, the norm, the different and the discriminant.

* `star` is complex conjugation on the CM field `E` and on its integers `𝓞 E`.
* `Φ v` is the complex embedding chosen at the infinite place `v`: by `New.PlaceEmbedding` in
  general, and by `New.CMType`, which extends it, for CM fields.
* `New.volÔ E` is `2 ^ r₂ / √|disc E|`, with `r₂` the number of complex places of `E`.

## Main definitions and results

* `New.differentIdeal_eq_span_of_dvd`: a criterion for `f'(x)` to generate the different and for
  `𝓞 L = A[x]`.
* `New.mem_maximalRealSubfield_iff_star_eq`, `New.trace_maximalRealSubfield_eq_add_star`,
  `New.norm_maximalRealSubfield_eq_mul_star`: E⁺ is the fixed field of conjugation, and the trace
  and norm from `E` to E⁺ are `x + x̄` and `x x̄`.
* `New.differentIdeal_eq_top`, `New.abs_discr_eq_discr_maximalRealSubfield_sq`: under
  `New.HasPrimitiveRoot5040` the relative different is trivial and |disc E| = (disc E⁺)².
* `New.volÔ_eq`: the mass `New.volÔ` of the integral finite adeles in terms of the root
  discriminant.
* `New.exists_mixedEquiv_maximalRealSubfield`: the Minkowski space of E⁺ as real functions on the
  infinite places of `E`.
* `New.Variety.prod_embeddings_eq_prod_pairs`: a product over the complex embeddings of a totally
  complex field, grouped into conjugate pairs.
-/

/-! ## Differents and root discriminants -/

/-! ## The maximal real subfield: trace, norm, different and discriminant -/

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/

section Embeddings

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.Finset _root_.NumberField.IsTotallyComplex

namespace New.Variety

/-- For a polynomial `P` over a totally complex field, the roots of `P` under the conjugate of an
embedding `σ` are the complex conjugates of its roots under `σ`, with multiplicity. -/
lemma roots_map_conjugate {E : Type*} [Field E] [IsTotallyComplex E] (P : E[X]) (σ : E →+* ℂ) :
    (P.map (conjugate σ)).roots = (P.map σ).roots.map star := by
  -- Conjugating the coefficients of a split polynomial conjugates its roots.
  have h_conj : conjugate σ = (starRingEnd ℂ).comp σ := RingHom.ext (conjugate_coe_eq σ)
  simp only [h_conj, ← Polynomial.map_map, (IsAlgClosed.splits (P.map σ)).roots_map,
    starRingEnd_apply]

end New.Variety

end Embeddings
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.ImaginaryQuadraticField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The imaginary quadratic field ℚ(√−d): characters, Frobenius and splitting of primes

This file studies the imaginary quadratic field `K = ℚ(√-d)` (`New.QuadField`) for `d ≡ 3 mod 4`,
realised inside `ℂ`, and the Dirichlet characters attached to it. Throughout, `New.chiK d p` is the
Legendre symbol `(p / d)` of `p` modulo the prime `d`, and `New.QuadField.betaK d` is the algebraic
integer `(1 + √-d) / 2`. A finite place of `K` (`New.FinPlace`) is a nonzero prime of its ring of
integers. Below, `w` is a finite place that contains the rational prime `p`, and `w.q` is its
absolute norm. For a prime `d ≡ 7 mod 8` the file determines the ring of integers and the different
of `K`. For `d ≡ 3 mod 4` it shows how a rational prime `p` decomposes in `K`. It also proves two
consequences of lifting the exponent at `2` for integers, which do not involve `K`.

## Main definitions and results

* `New.chiK`, `New.quadTwist`: the Legendre symbol `(·/d)` as an integer-valued character, and its
  product with a complex character `χ` modulo `N`, a character modulo `N * d`.
* `New.QuadField`: the field. For `d ≡ 3` modulo `4` it is a quadratic CM field
  (the degree is `New.QuadField.finrank_eq_two`). For a prime `d ≡ 3` modulo `4` it embeds in any
  field of characteristic zero with a primitive `d`-th root of unity
  (`New.QuadField.embOfPrimitiveRoot`).
* `New.QuadField.different_eq_span_and_adjoin_betaK`: for a prime `d ≡ 7` modulo `8`, the integers
  of `K` are `ℤ[(1 + √-d) / 2]` and the different is `(√-d)`.
* `New.FinPlace.q_eq_pow_inertiaDeg`, `New.FinPlace.inertiaDeg_dvd_iff_forall_pow_eq`: the norm of
  `w` is `p ^ f` with `f` the residue degree, and `f` is the order of Frobenius;
  `New.FinPlace.exists_q_eq_pow` states both together.
* `New.QuadField.q_eq_iff_chiK_ne_neg_one`: for `d` a prime `≡ 7 mod 8`
  (`New.PrimeSevenModEight`), `w` has degree one iff the Legendre symbol `(p / d)` is not `-1`.
* `New.QuadField.span_eq_or_exists_span_eq_mul`: `p` is inert in `K`, or it is the product of two
  places of degree one; `New.QuadField.prime_inert_or_eq_mul` also lists the places above `p`.
-/

noncomputable section

/-!
## The field ℚ(√−d), its quadratic character and its ring of integers

`star` on `K` and on its integers is complex conjugation.
-/

section QuadField

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar

namespace New

instance instFactPrimeValNat_solutions (d : Nat.Primes) : Fact d.val.Prime := ⟨d.prop⟩

/-! ### The field `K = ℚ(√-d)` -/

end New

end QuadField

/-! ## Residue degrees, Frobenius, and 2-adic lifting the exponent -/

/-! ## Decomposition of rational primes in K -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.EntireLFunction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quadratic twists, polar functions and logarithmic derivatives of Dirichlet L-functions

This part shows that the twist of a Dirichlet character by the Legendre symbol of an odd prime not
dividing the modulus is not principal. It defines `New.IsPolar`, the condition that a Laplace-type
transform of an error term continues meromorphically with at most simple poles in the right
half-plane. It also expresses `∑ χ(n) Λ(n) n^{-s}` through the logarithmic derivative of
`New.entireL χ` and identifies the residues of that logarithmic derivative with the orders of the
zeros of `New.entireL χ`.

## Main definitions and results

* `New.quadTwist_ne_one`: the twist of a character modulo `N` by the Legendre symbol `(·/d)`, for an
  odd prime `d` prime to `N`, is not principal.
* `New.IsPolar`: `E` is measurable, `|E v| ≤ C e^v` for `v ≥ 0`, and `∫₀^∞ E(v) e^{(1-s)v} dv`
  continues to a meromorphic function of `s` with at most simple poles of residue `r ρ` in
  `re ρ > 0`.
* `New.LSeriesHasSum_mul_vonMangoldt`: `∑ χ(n) Λ(n) n^{-s}` in terms of the logarithmic derivative
  of `New.entireL χ`.
* `New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`: the residues of that logarithmic
  derivative are the orders of the zeros of `New.entireL χ`.

Notions from other files:
* `New.entireL`: The entire function equal to L(s, χ) if χ is not principal, and to the continuation
  of (s − 1)L(s, χ) if χ is principal.

## Relation to the literature

Known; see `Lib.Analytic.Landau` for sources.
-/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### The quadratic twist of a character -/

/-! ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `ℂ` whose poles in
`re s > 0` are at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    -- (c) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/-! ### The logarithmic derivative of a Dirichlet L-function -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.ZeroSymmetry
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Zeros of L(s, χ) and of L(1 − s, χ⁻¹)

`New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero` shows that a zero `s` of L(·, χ) with
`s.re ≠ 0` and `s ≠ 1` is either a pole of `χ.gammaFactor` or gives the zero `1 - s` of L(·, χ⁻¹),
extending the symmetry given by the functional equation from primitive to all Dirichlet characters.

## Relation to the literature

Known result: the symmetry of the zeros, a consequence of the functional equation for Dirichlet
L-functions. Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Corollaries 10.3
and 10.8.
-/

open _root_.Complex _root_.DirichletCharacter _root_.CharZero _root_.Nat.Prime

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- For a Dirichlet character `χ` and `re s ≠ 0`, the product of the inverse Euler factors
`1 - χ(p) p ^ (-s)` over the primes `p` dividing `M` does not vanish. -/
lemma New.prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp_mem h_factor ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  -- A vanishing factor means `χ p = p ^ s`. As `conj (χ p) = (χ p)⁻¹`, comparing norms gives
  -- `re s = -re s`.
  have hχp : χ p = (p : ℂ) ^ s := by
    rwa [sub_eq_zero, cpow_neg, eq_comm, mul_inv_eq_one₀ (by simp [hp.ne_zero])] at h_factor
  have h_conj : star (χ p) = (χ p)⁻¹ := by rw [χ.star_apply', χ.inv_apply_eq_inv']
  have h_norm : ‖χ p‖ = (p : ℝ) ^ s.re := by rw [hχp, norm_natCast_cpow_of_pos hp.pos]
  have h_rpow : (p : ℝ) ^ s.re = (p : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg p.cast_nonneg, ← h_norm, ← norm_inv, ← h_conj, norm_star]
  have h_neg : s.re = -s.re :=
    (Real.rpow_right_inj (mod_cast hp.pos) (mod_cast hp.ne_one)).1 h_rpow
  exact h_re (self_eq_neg.1 h_neg)

/-- Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
mod M for some divisor M ≥ 1 of N. -/
lemma New.exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ :=
  ⟨χ.conductor, χ.conductor_dvd_level, χ.primitiveCharacter, ⟨χ.conductor_ne_zero⟩,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- A character induced by `ψ` has the parity of `ψ`, hence the same gamma factor. -/
lemma New.gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by
  have h_neg_one : changeLevel hM ψ (-1) = ψ (-1) := by
    simpa [hM] using ψ.changeLevel_eq_cast_of_dvd hM (-1)
  rw [gammaFactor, gammaFactor, DirichletCharacter.Even, DirichletCharacter.Even, h_neg_one]

/-- Symmetry of the zeros: if L(s, χ) = 0, re s ≠ 0 and s ≠ 1, then either s is a pole of the gamma
factor of χ (where Mathlib gives it the value 0), or L(1 − s, χ⁻¹) = 0. The character need not be
primitive, and multiplicities are not compared.

This is a consequence of the functional equation for the primitive character inducing χ; it keeps
only the reflection s ↦ 1 − s of zeros from χ to χ⁻¹, not the identity itself or the root number. -/
lemma New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero (s : ℂ) (h_re : s.re ≠ 0)
    (h_ne_one : s ≠ 1) (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  -- Pass to the primitive character `ψ` inducing `χ` and use its functional equation.
  obtain ⟨M, hM, ψ, _, hψ, rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  -- `L(s, χ)` is `L(s, ψ)` times inverse Euler factors, which do not vanish at `s`.
  have hL : LFunction ψ s = 0 := by
    rw [LFunction_changeLevel hM ψ (.inr h_ne_one)] at hs
    exact (mul_eq_zero_iff_right (prod_euler_factor_ne_zero ψ h_re)).1 hs
  refine or_iff_not_imp_left.2 fun gamma_ne ↦ ?_
  rw [gammaFactor_changeLevel] at gamma_ne
  have hs_ne_zero : s ≠ 0 := fun h ↦ h_re (by simp [h])
  have hΛ : completedLFunction ψ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl hs_ne_zero)] at hL
    exact (div_eq_zero_iff.1 hL).resolve_right gamma_ne
  have hψ_inv : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hΛ_inv : completedLFunction ψ⁻¹ (1 - s) = 0 := by
    simp [hψ_inv.completedLFunction_one_sub, hΛ]
  have hL_inv : LFunction ψ⁻¹ (1 - s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (.inl (sub_ne_zero.2 h_ne_one.symm)),
      hΛ_inv, zero_div]
  rw [← map_inv, LFunction_changeLevel hM ψ⁻¹ (.inr (by simpa using hs_ne_zero)), hL_inv, zero_mul]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Voronoi
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: the generalised Bernoulli numbers of all characters mod N, corrected where they vanish for
reasons of parity, are the eigenvalues of one integer matrix. Its determinant is nonzero
(`New.OddPart.sum_mul_bernoulli_ne_zero`), is divisible by each eigenvalue, and is bounded by
the Fourier series of the Bernoulli polynomial. Voronoi's congruence
(`New.OddPart.voronoi_congruence_bernoulli`) links the Bernoulli numbers to the Stickelberger sums;
it rests on a congruence for power sums along an arithmetic progression
(`New.OddPart.exists_sq_dvd_factorial_mul_sum_pow_sub`).

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024.
-/

open _root_.Finset _root_.DirichletCharacter _root_.Matrix _root_.Nat _root_.Finset.Nat _root_.Polynomial _root_.Complex _root_.NeZero _root_.ZMod _root_.Real

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-- The Stickelberger property of `X` for `N` and `e`: a divisibility for each prime, and a
congruence for the Stickelberger sums. -/
structure IsStickelbergerBound (X : ℕ) : Prop where
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has
  `(c ^ e - 1) (c ^ (e + 1) - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- Let `c ≡ 1 mod N`, and let `ψ` be a character mod `N` with values in a domain `O` of
  characteristic `0` and `ψ(-1) = -(-1) ^ e`. Then some `w` in `O`, the same for every `m`, has
  `(c ^ (e + 1) - 1) X ≡ 2 w ∑ ⌊c a / (N m)⌋ a ^ e ψ(a)` modulo `m` for all `m ≥ 1` prime to `c`,
  the sum over `0 ≤ a < N m`. -/
  exists_natCast_dvd_sub_mul_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) (O : Type) [CommRing O] [IsDomain O]
    [CharZero O] (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ (m : ℕ) [NeZero m], m.Coprime c →
      (m : O) ∣
        (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)

/-- Trivial zeros: for a complex Dirichlet character χ mod N, not necessarily primitive, and
e ≥ 1, L(χ, −e) = 0 exactly when χ(−1) = (−1)^e. -/
lemma LFunction_neg_nat_eq_zero_iff (χ : DirichletCharacter ℂ N) (he : e ≠ 0) :
    χ.LFunction (-e) = 0 ↔ χ (-1) = (-1) ^ e := by
  -- As `L(χ⁻¹, 1 + e) ≠ 0`, the symmetry of the zeros leaves only the poles of the gamma factor;
  -- `-e` is one exactly when `e` has the parity of `χ`. Conversely, at a pole `gammaFactor` has
  -- the value `0`, so the quotient of the completed `L`-function by it is `0`.
  have h_symmetry := gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ (-e)
  simp_all [LFunction_ne_zero_of_one_le_re, LFunction_eq_completed_div_gammaFactor, gammaFactor,
    ite_eq_iff, Gammaℝ_eq_zero_iff]
  norm_cast at *
  grind [e.even_or_odd', χ.even_or_odd, neg_one_pow_eq_ite, Even.eval_neg, Odd.eval_neg]

omit [NeZero N] in
/-- A sum over `0 ≤ t < N K` equals the double sum over `t = a + i N` with `0 ≤ a < N` and
`0 ≤ i < K`. -/
lemma sum_range_mul_eq_sum_sum {α : Type*} [AddCommMonoid α] (F : ℕ → α) (K : ℕ) :
    ∑ t ∈ range (N * K), F t = ∑ a ∈ range N, ∑ i ∈ range K, F (a + i * N) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_range_succ, add_comm (N * K) a, mul_comm N K]

/-- A matrix whose entry at `(s, t)` depends only on `t / s` has every character as an
eigenvector. -/
lemma mulVec_mulChar_eq_sum_smul (g : ZMod N → ℤ) (O : Type) [CommRing O] (ψ : MulChar (ZMod N) O) :
    (of fun s t : (ZMod N)ˣ ↦ g (t / s).val).map (↑) *ᵥ (fun t : (ZMod N)ˣ ↦ ψ t.val) =
      (∑ t : ZMod N, ψ t * g t) • fun t : (ZMod N)ˣ ↦ ψ t.val := by
  ext s
  rw [mulVec, dotProduct, ← Equiv.sum_comp (.mulLeft s), Pi.smul_apply, smul_eq_mul, sum_mul]
  -- Sum over the units only: `ψ` vanishes on the other residues.
  apply sum_of_injOn (↑) Units.val_injective.injOn
  · exact fun u _ ↦ mem_coe.mpr (mem_univ (u : ZMod N))
  · intro i _ hi
    have h_not_unit : ¬IsUnit i := fun ⟨u, hu⟩ ↦ hi ⟨u, by simp, hu⟩
    simp [ψ.map_nonunit h_not_unit]
  · -- The term at `s i` is the term at `i` once `s` cancels in `(s i) / s`.
    intro i _
    simp [mul_div_cancel_left s i]
    ring

/-- For `e ≥ 1` and `0 ≤ x ≤ 1`, the Bernoulli function satisfies `|B_{e+1}(x)| < 17 (e + 1)!`,
by its Fourier series. -/
lemma abs_bernoulliFun_lt (he_ne : e ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |bernoulliFun (e + 1) x| < (e + 1)! * 17 := by
  -- The Fourier series gives `(2π)^(e+1) |B_{e+1}(x)| ≤ (e+1)! π²`, and `π² < 17`.
  have h_fourier :
      ‖-(2 * π * I) ^ (e + 1) / (e + 1)! * bernoulliFun (e + 1) x‖ ≤ π ^ 2 / 6 * 6 := by
    refine (hasSum_one_div_nat_pow_mul_fourier (by omega) hx).norm_le_of_bounded
      (hasSum_zeta_two.mul_right 6) fun n ↦ ?_
    grw [norm_mul, norm_add_le]
    cases n with
    | zero => simp
    | succ k =>
      -- `fourier` has norm `1`, and `(k + 1) ^ (e + 1) ≥ (k + 1) ^ 2` as `e ≥ 1`.
      simp [norm_exp, -Nat.cast_add]
      bound [he_ne.pos]
  have h_bound : (2 * |π|) ^ (e + 1) * |bernoulliFun (e + 1) x| ≤ (e + 1)! * π ^ 2 := by
    simpa [field] using h_fourier
  have h_base : 1 ≤ (2 * |π|) ^ (e + 1) :=
    one_le_pow₀ (by linarith [two_le_pi, le_abs_self π])
  calc |bernoulliFun (e + 1) x|
      ≤ (2 * |π|) ^ (e + 1) * |bernoulliFun (e + 1) x| :=
        le_mul_of_one_le_left (abs_nonneg _) h_base
    _ ≤ (e + 1)! * π ^ 2 := h_bound
    _ < (e + 1)! * 17 := by
      gcongr
      nlinarith [pi_le_four, pi_pos]

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AbsIntegrallyClosed
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Absolutely integrally closed rings and their stability properties; Frobenius powers

* `New.Variety.frobPow`: the ring endomorphism `x ↦ x ^ p ^ f`, for a prime `p` with `p = 0` in
  the ring.
* `New.Variety.IsAbsIntegrallyClosed`: every monic polynomial of positive degree has a root (the
  ring need not be a domain).
* The property passes to subrings that are integrally closed in the ring
  (`New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`), to quotients
  (`New.Variety.IsAbsIntegrallyClosed.of_surjective`) and to localisations
  (`New.Variety.IsAbsIntegrallyClosed.of_isLocalization`). For a field it means algebraically
  closed: algebraically closed fields have it by an instance, and
  `New.Variety.IsAbsIntegrallyClosed.isAlgClosed` gives the converse.
* `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`,
  `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`: for `f : A →+* B` from an
  absolutely integrally closed ring into a domain, roots in `B` of monic polynomials over `A` lift
  to roots in `A`, so integral elements lie in the image.
-/

open _root_.Polynomial _root_.IsLocalization

namespace New.Variety

/-- The ring endomorphism `x ↦ x ^ p ^ f` of a commutative ring `B` in which the prime `p` is
zero. -/
@[simps! -fullyApplied]
def frobPow {p : ℕ} {B : Type*} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0) (f : ℕ) :
    B →+* B :=
  -- The map is additive because the mixed terms of the binomial expansion are multiples of `p`.
  RingHom.mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, h])

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.AdicCompletion
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adic completeness: p-adic tools, extension by continuity, topological bases

This file collects tools on adic completeness over a commutative ring. It covers normed fields over
`ℚ_[p]`, divisibility by powers of an element `π`, maps of adic completions, monoid actions by ring
endomorphisms, extension of linear maps by adic continuity, and topological bases. In the results on
topological bases, `I` is an ideal of `S`, often `I = (p, z)`, and `M` is an `S`-module. For
`c : New.Lift.AdicBasis I M`, the `c.b i` are its vectors and the `c.coord i` its coordinate forms.

## Main definitions and results

* `New.shiftDiff`: the operator `(x_j) ↦ (x_j - π x_{j+1})` on sequences. By
  `New.isPrecomplete_of_shiftDiff_surjective`, if it is onto for `π = x` and for `π = y`, then
  `(x, y)`-adic Cauchy sequences converge.
* `New.Adic.ringHom_ext_of_approx`: two ring maps `F`, `G` from `A` to a `p`-adically separated ring
  are equal if every element of `A` is congruent, modulo each power of `p`, to an element on which
  they agree.
* `New.adicMap`: a ring map that carries `I` into `J` induces a map of adic completions.
* `New.exists_adic_extension`: a linear map `g` into an `I`-adically complete module extends along a
  map `β` with dense image, if `β f ∈ I ^ (n + n) • ⊤` implies `g f ∈ I ^ n • ⊤` for all `n`.
* `New.Lift.exists_adicBasis`: an `I`-adic topological basis of `M` over `S` exists when
  `I = (p, z)` is maximal, `S` is `I`-adically complete, `p` is zero or injective on `M`, and `z` is
  injective on `M / p M`. It may be taken to contain given vectors independent modulo `I M`.
* `New.free_finite_of_rank_le`: over a ring `S` that is complete for a maximal ideal `(p, z)`, a
  separated module of finite rank on which `p, z` behave as a regular sequence (or `p = 0` and `z`
  is regular) is finite and free. The proof uses the topological basis of
  `New.Lift.exists_adicBasis`.

Notions of this file:
* `New.Lift.AdicBasis`: a topological basis of `M` over `S` for the `I`-adic topology: vectors `b i`
  whose finite combinations are dense, with linear forms `coord i` on `M` that read off the
  coefficients of a finite combination.

## Relation to the literature

Known; see `Lib.PadicComparison.Completion` for sources.
-/

noncomputable section

/-!
## p-adic normed fields and divisibility by powers of π

* `New.PadicField`: normed fields over `ℚ_[p]`. `New.norm_p_eq_inv` gives the norm of `p` there,
  and `Nat.Coprime.norm_natCast_eq_one` that of natural numbers prime to `p`.
* `New.valRingCp`: the ring of integers of `ℂ_p`, a valuation ring with fraction field `ℂ_p`.
* `New.pow_dvd_of_map`, `New.smodEq_span_pow_iff_dvd`, `New.eq_of_forall_pow_dvd_sub`,
  `New.isUnit_of_dvd_sub`: divisibility by powers of `π`, and its use in `π`-adically separated or
  complete rings.
-/

/-! ## Ring maps to a p-adically separated ring that agree on a dense set -/

namespace New

/-!
## Maps of adic completions and monoid actions by ring endomorphisms

* `New.PrincipalCompletion R π`: the `π`-adic completion of a ring `R`.
* `New.Adic.pow_dvd_iff_evalₐ_eq_zero`, `New.Adic.exists_approx`, `New.Adic.pow_dvd_iff`,
  `New.Adic.eq_zero_of_forall_pow_dvd`: the `π`-adic completion of `R` in terms of divisibility by
  powers of `π`.
* `New.actionOfHoms`, `New.extendAction`, `New.locAction`, `New.wittAction`: an action of a monoid
  `M` by ring endomorphisms, from a multiplicative family, and its extension along a ring map, to a
  localisation and to Witt vectors.
-/

/-!
## Extension by adic continuity and topological bases over a (p, z)-adic ring

The basis of `New.Lift.exists_adicBasis` lifts a basis of `M / I M`. By
`New.comap_span_pow_smul_le`, used twice, a combination that lies in `(p ^ n, z ^ n) M` has its
coefficients in `(p ^ n, z ^ n)`. This gives continuity.
-/

section AdicExtension

open _root_.Quot _root_.Ideal _root_.Submodule _root_.Finsupp _root_.AdicCompletion _root_.SModEq _root_.Function _root_.Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)

/-- A module that embeds linearly in a product of copies of an `I`-adically separated module is
`I`-adically separated. -/
lemma isHausdorff_of_injective_pi [IsHausdorff I F] {ι : Type*} (f : M →ₗ[S] ι → F)
    (hf : Function.Injective f) : IsHausdorff I M := by
  -- If `x` and `y` agree in the completion of `M`, so do the coordinates of `f x` and `f y`.
  refine of_injective_iff.mp fun x y hxy ↦ hf (funext fun i ↦ ?_)
  have h_coord : of I F ((LinearMap.proj i ∘ₗ f) x) = of I F ((LinearMap.proj i ∘ₗ f) y) := by
    rw [← map_of, ← map_of, hxy]
  exact of_inj.mp h_coord

end AdicExtension

end New

/-! ## Finite freeness from a bound on the rank -/

/-!
## The subgroup nX of multiples and the p-adic filtration

`New.Period.nsmulRange n X` is the subgroup `n X` of an abelian group `X`.
-/

namespace New.Period

open _root_.Ideal _root_.Submodule

/-- The subgroup nX of an abelian group X, for a natural number n. -/
abbrev nsmulRange (n : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) n).range

variable {X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [CommRing S] [Module S X] [Module S Y]
  {p : ℕ}

/-- A linear map carries the subgroup `n X` of multiples into `n Y`. -/
lemma nsmulRange.map_mem (f : X →ₗ[S] Y) {n : ℕ} {x : X} :
    x ∈ nsmulRange n X → f x ∈ nsmulRange n Y := by
  rintro ⟨a, rfl⟩
  exact ⟨f a, (map_nsmul f n a).symm⟩

end New.Period

/-!
## Approximation and membership through the coordinates of a basis

* `New.Lift.AdicBasis.mem_of_coord`, `New.Lift.AdicBasis.eq_zero_of_coord`: a submodule
  containing `I ^ n A` contains `y` if it contains every `c.coord i y • c.b i`. If `A` is
  `I`-adically separated, an element with all coordinates zero is zero.
-/

/-!
## Successive approximation in complete modules

* Two instances: `New.shiftDiff π` is injective on a `π`-adically separated module and surjective on
  a `π`-adically complete one.
* `New.exists_eq_pow_mul_of_not_forall_dvd`: an element that is not divisible by all powers of `π`
  is `π ^ n * c` with `c` not divisible by `π`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesCongruences
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series of the form `∑_{i ∈ I} z ^ p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the series `∑_{i ∈ I} z ^ p ^ i`.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two series `∑_{i ∈ I} z ^ p ^ i`
  has only terms of the degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`, `New.continuous_pderiv`: substitution of finitely
  many series without constant term and differentiation are continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

/-! ## Series with prime power exponents -/

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

/-- If `π` divides the prime `p` in `R`, then `p ^ j`-th powers are additive modulo `π`. -/
lemma dvd_sum_pow_sub_sum {p : ℕ} [Fact p.Prime] {π : R} (hπ : π ∣ (p : R)) (t : Finset ι)
    (f : ι → R) (j : ℕ) : π ∣ (∑ i ∈ t, f i) ^ p ^ j - ∑ i ∈ t, f i ^ p ^ j := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  nontriviality R ⧸ Ideal.span {π}
  have h_char : CharP (R ⧸ Ideal.span {π}) p := by
    rwa [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_dvd]
  simp only [map_pow, map_sum, sum_pow_char_pow]

/-- If the series `Z x` have no constant term, then the monomial `∏_x Z x ^ d x` has order at least
the total degree of `d`. -/
lemma degree_le_order_prod_pow {Z : σ → MvPowerSeries τ R}
    (hZ : ∀ x : σ, constantCoeff (Z x) = 0) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ (d.prod fun (x : σ) (k : ℕ) ↦ Z x ^ k).order :=
  calc (d.degree : ℕ∞) = ∑ x ∈ d.support, (d x : ℕ∞) := by simp [Finsupp.degree_apply]
    _ ≤ ∑ x ∈ d.support, (Z x ^ d x).order :=
        Finset.sum_le_sum fun x _ ↦ le_order_pow_of_constantCoeff_eq_zero (d x) (hZ x)
    _ ≤ (∏ x ∈ d.support, Z x ^ d x).order := le_order_prod _ _

/-- Substitution of series `Z x` without constant term for finitely many variables `x` is continuous
in the topology of coefficientwise convergence. -/
lemma continuous_subst_of_constantCoeff_eq_zero [Finite σ] [TopologicalSpace R]
    [IsTopologicalRing R] {Z : σ → MvPowerSeries τ R} (hZ : ∀ x : σ, constantCoeff (Z x) = 0) :
    Continuous fun F : MvPowerSeries σ R ↦ F.subst Z := by
  -- Each coefficient of `F.subst Z` is a linear form in finitely many coefficients of `F`.
  have h_fin (n : ℕ) : {d : σ →₀ ℕ | d.degree ≤ n}.Finite := Finsupp.finite_of_degree_le n
  have h_coeff (m : τ →₀ ℕ) (F : MvPowerSeries σ R) : coeff m (F.subst Z) =
      ∑ d ∈ (h_fin m.degree).toFinset, coeff d F * coeff m (d.prod fun x k ↦ Z x ^ k) := by
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hZ)]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    by_contra h_not_mem
    have h_lt : m.degree < d.degree := by simpa using h_not_mem
    have h_zero : coeff m (d.prod fun x k ↦ Z x ^ k) = 0 :=
      coeff_of_lt_order ((Nat.cast_lt.2 h_lt).trans_le (degree_le_order_prod_pow hZ d))
    exact hd (by simp only [h_zero, smul_zero])
  refine continuous_pi fun m ↦ (continuous_congr (h_coeff m)).2 ?_
  exact continuous_finsetSum _ fun d _ ↦ (continuous_coeff R d).mul continuous_const

/-- A family of power series is summable, in the topology of coefficientwise convergence, if for
each `n` only finitely many of its members have order at most `n`. -/
lemma summable_of_finite_order_le [TopologicalSpace R] {f : ι → MvPowerSeries σ R}
    (hf : ∀ n : ℕ, {i : ι | (f i).order ≤ n}.Finite) : Summable f :=
  summable_iff_summable_coeff.2 fun d ↦
    summable_of_hasFiniteSupport ((hf d.degree).subset fun _ hi ↦ order_le hi)

/-- The family `l e j • G e ^ p ^ j`, indexed by `e ∈ S` and `j ∈ ℕ`, is summable if `1 < p` and
each `G e` has order at least `p ^ e + 1`. -/
lemma summable_smul_pow_pow [TopologicalSpace R] {p : ℕ} (hp : 1 < p) {G : ℕ → MvPowerSeries σ R}
    (hG : ∀ e : ℕ, ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (G e).order) (S : Set ℕ) (l : ℕ → ℕ → R) :
    Summable fun x : S × ℕ ↦ l x.1 x.2 • G x.1 ^ p ^ x.2 := by
  have h_fin (n : ℕ) : {x : S × ℕ | (x.1 : ℕ) ≤ n ∧ x.2 ≤ n}.Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).prod (Set.finite_Iic n)
  refine summable_of_finite_order_le fun n ↦ (h_fin n).subset ?_
  rintro ⟨⟨e, he⟩, j⟩ (hx : (l e j • G e ^ p ^ j).order ≤ n)
  have h_order : ((p ^ j * (p ^ e + 1) : ℕ) : ℕ∞) ≤ n :=
    calc ((p ^ j * (p ^ e + 1) : ℕ) : ℕ∞) = p ^ j • ((p ^ e + 1 : ℕ) : ℕ∞) := by simp [mul_add]
      _ ≤ p ^ j • (G e).order := by grw [hG e]
      _ ≤ (G e ^ p ^ j).order := by grw [← le_order_pow]
      _ ≤ n := le_order_smul.trans hx
  have h_degree : p ^ j * (p ^ e + 1) ≤ n := Nat.cast_le.1 h_order
  have he_lt : e < p ^ e := Nat.lt_pow_self hp
  have hj_lt : j < p ^ j := Nat.lt_pow_self hp
  exact ⟨show e ≤ n by nlinarith, show j ≤ n by nlinarith⟩

end New

end SeriesCongruences

/-! ## Congruences in one variable -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FiniteFourier
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orthogonality, Fourier inversion and matrix Gauss sums over a finite ring

Finite Fourier analysis on matrices over a finite commutative ring `R`, for a primitive additive
character `ψ` (no multiple `ψ (r * ·)` with `r ≠ 0` is trivial).

* `New.exists_isPrimitive_apply_eq_of_surjective`, `New.exists_primitive_residue_addChar`: a
  character of a ring `F` for which the subring `O` is self-dual induces a primitive character of a
  suitable quotient ring of `O`.
* `New.sum_addChar_dotProduct`, `New.sum_addChar_trace_mul`: orthogonality; the sum of `ψ` along
  a nonzero linear form on vectors or on matrices is `0`.
* `New.Exchange.matrixFourier`, `New.Exchange.matrixFourier_matrixFourier`: the transform
  `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`, not normalised, and its inversion formula.
* `New.exists_sum_smul_addChar_trace_eq`: every function on matrices is a linear combination of
  the characters `y ↦ ψ (tr (y u))`.
* `New.Exchange.exists_matrixFourier_eq_mul_inv_det`: the transform of a function with
  `S (g d) = χ (det g) S d`, for a multiplicative character `χ` (zero off the units) that is
  primitive, `New.Exchange.IsPrimitiveMulChar`, and the modulus of the Gauss sum of `χ ∘ det`.

## Relation to the literature

Known; see `Lib.Weil.TameGaussSum` for sources.
-/

open _root_.Matrix _root_.Finset _root_.Fintype _root_.AddChar _root_.Function

namespace New

variable {R F a N : Type*} [CommRing R]

variable [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]

/-! ### The Fourier transform on matrices -/

/-- The Fourier transform of a function `f` on `N × a` matrices, a function on `a × N` matrices:
`ρ ↦ ∑ v, f v * ψ (tr (ρ v))`, with no normalising factor. -/
noncomputable def Exchange.matrixFourier (ψ : AddChar R ℂ) (f : Matrix N a R → ℂ)
    (ρ : Matrix a N R) : ℂ :=
  ∑ v : Matrix N a R, f v * ψ (ρ * v).trace

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.FourierTransforms
attribute [-instance] _root_.GRHReadable.New.instFactPrimeValNat_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier inversion for periodic functions and decay of Fourier transforms

This file develops Fourier analysis on a compact quotient `B ⧸ B₀` of a topological abelian group,
for a family of characters given in advance. `New.IsContPeriodic B₀ F` says that `F` is continuous
and `B₀`-periodic, and `New.quotMean B₀ F` is its mean over `B ⧸ B₀` for the Haar probability
measure.

## Main definitions and results

* `New.IsDualFamily`: a family `χ i` of characters of `B` trivial on `B₀`, multiplicative in the
  index, that separates the points of `B ⧸ B₀`.
* `New.IsDualFamily.tsum_coeff_eq_quotMean`: the mean of a series of characters with summable
  coefficients.
* `New.IsDualFamily.fourier_inversion`: Fourier inversion, from `New.stone_weierstrass_span`.
* `New.IsDualFamily.eq_zero_of_quotMean_mul_eq_zero`: a periodic function vanishes if its Fourier
  coefficients vanish at the characters that respect its quasi-periods (`New.RespectsQuasiPeriods`).
* `New.exists_pow_mul_norm_fourier_le`: for smooth `c` and `q`, with `c` supported in a compact set
  `K`, for `0 < ‖a‖ ≤ 1` and every `M`, the norm of the Fourier transform of `c · exp (q / a)` at
  `b` is at most a constant times the supremum over `K` of `‖exp (q / a)‖` divided by
  `(‖a‖ * (1 + ‖b‖)) ^ M`.

## Relation to the literature

The results of this file include the Stone–Weierstrass theorem for a monoid of functions, Fourier
inversion on a compact quotient of an abelian group, and the decay of Fourier transforms by
integration by parts.
-/

/-! ## Dual families of characters and Fourier inversion -/

/-!
## Decay of Fourier transforms by integration by parts

The estimate `New.exists_pow_mul_norm_fourier_le` is proved by induction on the order of decay, with
one integration by parts at each step. Two lemmas prepare that step: a lower bound for the factor
by which the integration by parts multiplies the Fourier transform, and the product rule for
`g * exp (h / a)`.
-/

section NonstationaryPhase

open _root_.Complex _root_.Real _root_.SchwartzMap _root_.FourierTransform _root_.ContDiff _root_.MeasureTheory _root_.LineDeriv

/-- For a vector `b` of a real inner product space and `v = ‖b‖⁻¹ • b` (which is `0` if `b = 0`),
the number `i + 2 π i ⟪b, v⟫` has norm at least `1 + ‖b‖`: its imaginary part is `1 + 2 π ‖b‖`. -/
lemma New.one_add_norm_le_norm_I_add_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : V) :
    1 + ‖b‖ ≤ ‖(Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ)‖ := by
  have h_inner : inner ℝ b (‖b‖⁻¹ • b) = ‖b‖ := by simp [inner_smul_right, field, sq]
  calc 1 + ‖b‖
    _ ≤ 1 + 2 * π * ‖b‖ := by nlinarith [norm_nonneg b, two_le_pi]
    _ = (Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ).im := by simp [h_inner]
    _ ≤ _ := im_le_norm _

/-- The product rule for the derivative of `g * exp (h / a)` in the direction `v`. -/
lemma fderiv_mul_exp_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : ℂ)
    (v : E) :
    fderiv ℝ (fun y : E ↦ g y * Complex.exp (h y / a)) x v =
      fderiv ℝ g x v * Complex.exp (h x / a) +
        g x * (Complex.exp (h x / a) * (fderiv ℝ h x v / a)) := by
  simp only [div_eq_mul_inv]
  rw [(hg.hasFDerivAt.fun_mul (hh.hasFDerivAt.mul_const a⁻¹).cexp).fderiv]
  simp [add_comm, mul_comm]

/-- Let `c` and `q` be smooth functions of a parameter `s : T` and a point `x : ℂ^n`, with
`c (s, x) = 0` for `x` off the compact set `K`. For each `M` there is a `C` such that, for
`‖s‖ ≤ 1`, `‖a‖ ≤ 1`, `a ≠ 0` and every bound `D` of `‖exp (q (s, ·) / a)‖` on `K`, the Fourier
transform of `c (s, ·) * exp (q (s, ·) / a)` at any `b`, times `(‖a‖ * (1 + ‖b‖)) ^ M`, has norm at
most `C * D`. Proof: induction on `M`, for all parameter spaces `T`. One integration by parts in the
direction `v` of `b` gives a function of the same kind, with `v` and `a` as further parameters. -/
lemma New.exists_pow_mul_norm_fourier_le {n T : Type} [Fintype n] [NormedAddCommGroup T]
    [NormedSpace ℝ T] [ProperSpace T] {K : Set (EuclideanSpace ℂ n)} (hK : IsCompact K) (M : ℕ)
    {c q : T × EuclideanSpace ℂ n → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ (s : T) (x : EuclideanSpace ℂ n), x ∉ K → c (s, x) = 0) :
    ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ n) (s : T) (a : ℂ) (D : ℝ), ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 →
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : EuclideanSpace ℂ n ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by
  induction M generalizing T with
  | zero =>
    -- Bound the integral by the supremum of the integrand times the volume of `K`.
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ Metric.closedBall (0 : T) 1 ×ˢ K, ‖c p‖ ≤ B :=
      ((isCompact_closedBall 0 1).prod hK).exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨B * volume.real K, fun b s a D hs ha_le ha_ne hD ↦ ?_⟩
    have h_bound (x : EuclideanSpace ℂ n) (hx : x ∈ K) :
        ‖𝐞 (-inner ℝ x b) • (c (s, x) * (q (s, x) / a).exp)‖ ≤ B * D := by
      simpa using norm_mul_le_of_le (hB (s, x) ⟨mem_closedBall_zero_iff.2 hs, hx⟩) (hD x hx)
    rw [fourier_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun x hx ↦ by simp [h_zero s x hx]]
    simpa [mul_right_comm] using norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h_bound
  | succ M ih =>
    -- With `F = c · exp (q / a)` one has `a • (I • F + ∂_{v} F) = c' · exp (q / a)`; the new
    -- amplitude `c'` is smooth in `x` and in the parameters `(s, v, a)`, and vanishes off `K`.
    let c' : (T × EuclideanSpace ℂ n × ℂ) × EuclideanSpace ℂ n → ℂ := fun ((s, v, a), x) ↦
      a * (I * c (s, x) + fderiv ℝ (fun y ↦ c (s, y)) x v) +
        c (s, x) * fderiv ℝ (fun y ↦ q (s, y)) x v
    have h_supp : ∀ (p : T × EuclideanSpace ℂ n × ℂ) (x : EuclideanSpace ℂ n), x ∉ K →
        c' (p, x) = 0 := fun (s, v, a) x hx ↦ by
      have h_near : (fun y ↦ c (s, y)) =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hK.isClosed.compl_mem_nhds hx) (h_zero s)
      simp [c', h_near.fderiv_eq, h_zero s x hx]
    obtain ⟨C, hC⟩ :=
      ih (c := c') (q := fun ((s, _), x) ↦ q (s, x)) (by fun_prop) (by fun_prop) h_supp
    refine ⟨C, fun b s a D hs ha_le ha_ne hD ↦ ?_⟩
    let v : EuclideanSpace ℂ n := ‖b‖⁻¹ • b
    let F : 𝓢(EuclideanSpace ℂ n, ℂ) := HasCompactSupport.toSchwartzMap
      (f := fun x ↦ c (s, x) * (q (s, x) / a).exp)
      (.intro hK fun x hx ↦ by simp [h_zero s x hx]) (by fun_prop)
    have h_parts (x : EuclideanSpace ℂ n) :
        c' ((s, v, a), x) * (q (s, x) / a).exp = (a • (I • F + ∂_{v} F)) x := by
      have hc_diff : Differentiable ℝ c := hc.differentiable (by simp)
      have hq_diff : Differentiable ℝ q := hq.differentiable (by simp)
      have h_leibniz : ∂_{v} F x = fderiv ℝ (fun y ↦ c (s, y)) x v * (q (s, x) / a).exp +
          c (s, x) * ((q (s, x) / a).exp * (fderiv ℝ (fun y ↦ q (s, y)) x v / a)) :=
        fderiv_mul_exp_div_apply (by fun_prop) (by fun_prop) a v
      change _ = a * (I * (c (s, x) * (q (s, x) / a).exp) + ∂_{v} F x)
      simp only [h_leibniz, c']
      field
    -- On the Fourier side the operator is multiplication by `a * (I + 2 π I ⟪b, v⟫)`.
    have h_fourier :
        𝓕 (a • (I • F + ∂_{v} F)) b = a * (I + 2 * π * I * inner ℝ b v) * 𝓕 F b := by
      simp (disch := fun_prop) [fourier_lineDerivOp_eq, add_mul, mul_add, mul_assoc]
    have h_factor : 1 + ‖b‖ ≤ ‖(I + 2 * π * I * inner ℝ b v : ℂ)‖ :=
      one_add_norm_le_norm_I_add_inner b
    -- So one factor `‖a‖ * (1 + ‖b‖)` is absorbed, and the induction hypothesis applies to `c'`.
    calc (‖a‖ * (1 + ‖b‖)) ^ (M + 1) * ‖𝓕 F b‖
      _ ≤ (‖a‖ * (1 + ‖b‖)) ^ M * ‖𝓕 (a • (I • F + ∂_{v} F)) b‖ := by
        grw [h_fourier, norm_mul, norm_mul, ← h_factor, pow_succ, mul_assoc]
      _ ≤ C * D := by
        have h_param : ‖(s, v, a)‖ ≤ 1 := by
          simp [Prod.norm_def, hs, ha_le, v, norm_smul, inv_mul_le_one]
        rw [fourier_coe, ← funext h_parts]
        exact hC b (s, v, a) a D h_param ha_le ha_ne hD

end NonstationaryPhase
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.GaussianIntegral
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matrix norm estimates, the Ostrowski–Taussky inequality, and the complex Gaussian integral

This file proves estimates for complex matrices and computes the complex Gaussian integral on
`ι → ℂ`. Here `‖A‖` is the `ℓ²` operator norm. For accretive `A`, the integral of
`exp (-x* A (x - a))` against normalised Lebesgue measure is `(det A)⁻¹`.

## Main definitions and results

* `New.norm_apply_le_l2_opNorm`, `New.l2_opNorm_le_of_apply`: the operator norm bounds the entries,
  and for an `m × n` matrix it is at most `|m| |n|` times a bound for the entries.
* `New.ostrowski_taussky`: the Ostrowski–Taussky inequality, in the form
  `|det H| ≤ 2 ^ card n |det Θ|` when `0 ≤ H ≤ Θ + Θᴴ`.
* `Matrix.IsAccretive`: the matrices `A` with `A + Aᴴ` positive definite. Positive definite matrices
  are accretive (`Matrix.PosDef.isAccretive`), and accretive matrices have nonzero determinant
  (`Matrix.IsAccretive.det_ne_zero`).
* `New.Fock.normalizedVolume`: Lebesgue measure divided by `π ^ card ι`, so that `exp (-|x|²)` has
  integral `1`.
* `New.Fock.map_mulVec_addHaar_eq_smul`, `New.lintegral_eq_norm_det_sq_mul_lintegral_mulVec`: the
  change of variables by an invertible complex matrix `u`, whose real Jacobian is `‖det u‖ ^ 2`.
* `New.Fock.integral_gauss`: if `A` is accretive, the integral of `exp (-x* A (x - a))` is
  `(det A)⁻¹`.

## Relation to the literature

The Ostrowski–Taussky inequality and the complex Gaussian integral are known results.
-/

/-! ## Operator norm, matrix entries and the Ostrowski–Taussky inequality -/

namespace New

open _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

variable {m n : Type _} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℂ}

lemma l2_opNorm_single [DecidableEq m] {i : m} {j : n} {c : ℂ} : ‖single i j c‖ = ‖c‖ := by
  simp [← mul_self_inj, ← l2_opNorm_conjTranspose_mul_self, ← diagonal_single, Pi.norm_single]

/-- If all entries of an `m × n` complex matrix `A` have norm at most `M`, then the `ℓ²` operator
norm of `A` is at most `|m| |n| M`. -/
lemma l2_opNorm_le_of_apply {M : ℝ} (h_apply : ∀ (i : m) (j : n), ‖A i j‖ ≤ M) :
    ‖A‖ ≤ card m * card n * M := by
  classical
  -- `A` is the sum of `card m * card n` matrices with one entry each.
  grw [A.matrix_eq_sum_single, norm_sum_le, norm_sum_le, l2_opNorm_single.le, h_apply]
  simp [field]

lemma norm_apply_le_l2_opNorm (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  calc ‖A i j‖ = ‖WithLp.toLp 2 (A *ᵥ Pi.single j 1) i‖ := by simp
    _ ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j 1)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ := by simpa using A.l2_opNorm_mulVec (EuclideanSpace.single j 1)

end New

/-! ## Accretive matrices, normalised measure on `ι → ℂ` and the complex Gaussian integral -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Combinatorics
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The q-binomial theorem, fibre sums, and Schur polynomials in the coefficients

The q-binomial theorem is proved as a sum over the subspaces of a vector space over a field with `q`
elements. There is a lemma on grouping a finite sum by the fibres of a map. Schur polynomials are
defined without division, as integer polynomials in the coefficients of a monic polynomial; `s_l(r)`
denotes the Schur polynomial with exponent tuple `l`, evaluated at a tuple of roots `r`. Three
algebraic facts serve to extract values of Schur polynomials from vanishing linear forms.

## Main definitions and results

* `New.q_binomial_submodule`: the sum of `New.heckePolyCoeff X U` over the subspaces `U` of `W` is
  `New.SiegelWeil.qPochhammer q (dim W) X`.
* `New.Variety.genericSchur`, `New.Variety.rootCoeffEval`: the Schur polynomial in the coefficients,
  and evaluation at the coefficients of the monic polynomial with a given multiset of roots.
* `New.Variety.rootCoeffEval_genericSchur_mul_det`: the value times the Vandermonde determinant is
  `det (r i ^ l j)`.
* `New.Variety.sum_lagrange_smul_rootCoeffEval`: for distinct elements r₁, …, r_a of a field,
  summing s_l(r₁, …, X rᵢ, …) against the Lagrange factors ∏_{k ≠ i} (X rᵢ − r_k)/(rᵢ − r_k)
  gives s_l(r)·∑ⱼ X^(l j).
* `New.Variety.map_prod_rootCoeffEval_eq_zero`: a linear form that kills the families
  j ↦ ∏_{i, σ} ∏_{t ∈ x(j, σ)} (1 − c(i, σ)(α) t) for all α, with the c(i, σ) algebraically
  independent, kills the products over σ of polynomials of bounded degree in the coefficients of
  ∏_{t ∈ x(j, σ)} (X − t).

## Relation to the literature

Known results: the q-binomial theorem, counted over the subspaces of a finite vector space, and the
bialternant formula for Schur polynomials.
-/

/-! ## The q-binomial theorem over the subspaces of a finite vector space -/

section QBinomial

open _root_.Finset _root_.Module _root_.Submodule

-- Finite types of vectors and of subspaces are summed over through `Fintype.ofFinite`.
attribute [local instance low] Fintype.ofFinite

/-- The product of `1 - q ^ l * X` over `0 ≤ l < m`. For `q` the norm of a split place, it is the
Hecke polynomial of the trivial representation in rank `m`. -/
@[simp]
noncomputable abbrev New.SiegelWeil.qPochhammer (q m : ℕ) (X : ℂ) : ℂ :=
  ∏ l ∈ range m, (1 - (q : ℂ) ^ l * X)

/-- The number `(-X) ^ d * q ^ (d choose 2)` attached to a subspace `U` of `k^n` of dimension `d`,
where `q` is the number of elements of `k`. -/
noncomputable abbrev New.heckePolyCoeff {n k : Type*} [Field k] (X : ℂ) (U : Submodule k (n → k)) :
    ℂ :=
  (-X) ^ finrank k U * (Nat.card k : ℂ) ^ (finrank k U).choose 2

/-- If `W` covers `H` in the lattice of subspaces, then a subspace `U ≤ W` is spanned by `U ⊓ H` and
any vector of `U` outside `H`. -/
lemma New.inf_sup_span_singleton_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W) {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    U ⊓ H ⊔ k ∙ v = U := by
  have span_le : k ∙ v ≤ U := by simpa
  have lt_sup : H < H ⊔ k ∙ v := left_lt_sup.2 (by simpa)
  have sup_eq : H ⊔ k ∙ v = W :=
    (hHW.eq_or_eq lt_sup.le (sup_le hHW.le (span_le.trans hU))).resolve_left lt_sup.ne'
  rw [inf_sup_assoc_of_le _ span_le, sup_eq, inf_of_le_left hU]

/-- If `W` covers `H` in the lattice of subspaces, then `U ⊓ H` has codimension one in every
subspace `U ≤ W` that is not contained in `H`. -/
lemma New.finrank_eq_finrank_inf_add_one_of_covBy {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W)
    (hUH : ¬U ≤ H) : finrank k U = finrank k ↥(U ⊓ H) + 1 := by
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ U, v ∉ H := Set.not_subset.1 hUH
  rw [← finrank_sup_span_singleton (show v ∉ U ⊓ H by simp [hvH]),
    inf_sup_span_singleton_of_covBy hHW hU hv hvH]

open scoped _root_.Classical in
/-- If `W` covers `H` and `v` is a vector of `W` outside `H`, then `U ↦ U ⊓ H` is a bijection from
the subspaces `U ≤ W` containing `v` onto the subspaces of `H`; stated for sums of a function. -/
lemma New.sum_inf_eq_sum_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype (Submodule k V)] {H W : Submodule k V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (f : Submodule k V → ℂ) :
    ∑ U : Submodule k V with v ∈ U ∧ U ≤ W, f (U ⊓ H) = ∑ U : Submodule k V with U ≤ H, f U := by
  refine sum_nbij' (fun U ↦ U ⊓ H) (fun U ↦ U ⊔ k ∙ v) ?_ ?_ ?_ ?_ fun U _ ↦ rfl
  · simp
  · simp +contextual [hvW, hHW.le.trans', mem_sup_right]
  · simp +contextual [inf_sup_span_singleton_of_covBy hHW, hvH]
  · simp +contextual [sup_inf_assoc_of_le, (disjoint_span_singleton_of_notMem hvH).symm.eq_bot]

open scoped _root_.Classical in
/-- The q-binomial theorem for subspaces: for a subspace `W` of `k^n`, with `n` finite and `k` a
field with `q` elements, and for `X : ℂ`, the sum of `(-X) ^ dim U * q ^ (dim U choose 2)`
(`heckePolyCoeff X U`) over the subspaces `U ≤ W` is `∏ l < dim W, (1 - q ^ l * X)`
(`SiegelWeil.qPochhammer q (dim W) X`).

A variant of the finite q-binomial theorem as in Macdonald, with a sum over subspaces in place of
Gaussian binomial coefficients. -/
lemma New.q_binomial_submodule (n k : Type*) [Finite n] [Field k] [Finite k]
    (W : Submodule k (n → k)) (X : ℂ) :
    ∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U =
      SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
  -- Induction along a chain of hyperplanes H ⋖ W. A subspace U ≤ W not contained in H is
  -- (U ⊓ H) ⊔ k v for every v in U outside H; count such pairs (U, v) in two ways.
  let q : ℂ := Nat.card k
  have q_ne : q - 1 ≠ 0 := by simp [q, sub_eq_zero, Fintype.one_lt_card.ne']
  let : LocallyFiniteOrder (Submodule k (n → k)) := Fintype.toLocallyFiniteOrder
  induction le_iff_reflTransGen_covBy.1 (OrderBot.bot_le W) with
  | refl => simp [filter_eq', heckePolyCoeff]
  | @tail H W _ hHW ih =>
    -- The vectors of U outside H number q ^ (d + 1) - q ^ d, where d is the rank of U ⊓ H.
    let outsideH (U : Submodule k (n → k)) : Finset (n → k) := Set.toFinset (U \ ↑(U ⊓ H))
    have card_eq (U : Submodule k (n → k)) :
        (#(U : Set (n → k)).toFinset : ℂ) = q ^ finrank k U := by
      simp [q, card_eq_pow_finrank (K := k) (V := U)]
    have card_outsideH {U : Submodule k (n → k)} (hU : U ≤ W) (hUH : ¬U ≤ H) :
        (#(outsideH U) : ℂ) = q ^ finrank k ↥(U ⊓ H) * (q - 1) := by
      simp only [outsideH]
      rw [Set.toFinset_sdiff, cast_card_sdiff (Set.toFinset_mono (SetLike.coe_mono inf_le_left)),
        card_eq, card_eq, finrank_eq_finrank_inf_add_one_of_covBy hHW hU hUH]
      ring
    -- The coefficient of U is -X q ^ d times that of U ⊓ H; spread it evenly over these vectors.
    let weight : ℂ := -X / (q - 1)
    let notInH : Finset (Submodule k (n → k)) := univ.filter (· ≤ W) \ univ.filter (· ≤ H)
    have coeff_eq_sum (U : Submodule k (n → k)) (hU : U ∈ notInH) :
        heckePolyCoeff X U = ∑ v ∈ outsideH U, weight * heckePolyCoeff X (U ⊓ H) := by
      have ⟨hUW, hUH⟩ : U ≤ W ∧ ¬U ≤ H := by simpa [notInH] using hU
      rw [sum_const, nsmul_eq_mul, card_outsideH hUW hUH, heckePolyCoeff, heckePolyCoeff,
        finrank_eq_finrank_inf_add_one_of_covBy hHW hUW hUH, Nat.choose_succ_succ',
        Nat.choose_one_right]
      simp only [weight, q] at q_ne ⊢
      field
    -- For fixed v, the map U ↦ U ⊓ H is a bijection from the U ≤ W containing v onto the U ≤ H.
    have sum_fibre (v : n → k) (hv : v ∈ outsideH W) :
        ∑ U with v ∈ U ∧ U ≤ W, weight * heckePolyCoeff X (U ⊓ H) =
          weight * ∑ U with U ≤ H, heckePolyCoeff X U := by
      obtain ⟨hvW, hvH⟩ : v ∈ W ∧ v ∉ H := by simp_all [outsideH]
      rw [← mul_sum, sum_inf_eq_sum_of_covBy hHW hvW hvH]
    have mem_pairs_iff (U : Submodule k (n → k)) (v : n → k) : U ∈ notInH ∧ v ∈ outsideH U ↔
        U ∈ univ.filter (fun U ↦ v ∈ U ∧ U ≤ W) ∧ v ∈ outsideH W := by
      grind [SetLike.le_def, Submodule.mem_inf, SetLike.mem_coe]
    calc ∑ U with U ≤ W, heckePolyCoeff X U
      _ = ∑ v ∈ outsideH W, ∑ U with v ∈ U ∧ U ≤ W, weight * heckePolyCoeff X (U ⊓ H) +
          ∑ U with U ≤ H, heckePolyCoeff X U := by
        rw [← sum_comm' mem_pairs_iff, ← sum_congr rfl coeff_eq_sum,
          sum_sdiff (monotone_filter_right univ fun U _ hU ↦ hU.trans hHW.le)]
      _ = (1 - q ^ finrank k H * X) * ∑ U with U ≤ H, heckePolyCoeff X U := by
        rw [sum_congr rfl sum_fibre, sum_const, nsmul_eq_mul, card_outsideH le_rfl hHW.lt.not_ge,
          inf_of_le_right hHW.le]
        simp only [weight]
        field
      _ = SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
        rw [finrank_eq_finrank_inf_add_one_of_covBy hHW le_rfl hHW.lt.not_ge,
          inf_of_le_right hHW.le, ih, mul_comm, SiegelWeil.qPochhammer, SiegelWeil.qPochhammer,
          prod_range_succ]

end QBinomial

/-! ## Sums over an image grouped by fibres -/

/-- Let `S` be a finite set and `ψ` a map. If for `t ∈ S` the value `F (ψ t)` divided by the size of
the fibre of `ψ` in `S` through `t` is `G t / D`, and `G` has sum zero over `S`, then `F` has sum
zero over `ψ '' S`. -/
lemma New.Variety.finsum_image_eq_zero_of_fibers {T C : Type*} {S : Set T} (hS : S.Finite)
    (ψ : T → C) {G : T → ℂ} {F : C → ℂ} {D : ℂ} (h_sum : ∑ᶠ t ∈ S, G t = 0)
    (h_ratio : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) :
    ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  classical
  -- Group the sum `∑ G t / D` over `S` by the fibres of `ψ`: the fibre over `c` contributes `F c`.
  lift S to Finset T using hS
  rw_mod_cast [finsum_mem_finset_eq_sum] at h_sum ⊢
  have fibre (t : T) (ht : t ∈ S) : F (ψ t) = ∑ s ∈ S with ψ s = ψ t, G s / D := by
    -- By `h_ratio` the summand is constant on the fibre.
    have const : ∀ s ∈ {s ∈ S | ψ s = ψ t}, G s / D = F (ψ t) / {s ∈ S | ψ s = ψ t}.card := by
      simp +contextual [← h_ratio]
    rw [Finset.sum_eq_card_nsmul const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨t, by simp [ht]⟩))]
  rw [S.sum_image' (fun s ↦ G s / D) fibre, ← S.sum_div, h_sum, zero_div]

/-!
## Schur polynomials in the coefficients of a monic polynomial

A Schur polynomial in `a` variables is symmetric, so it is an integer polynomial in the coefficients
of `∏ (X - r i)`. Here it is defined in that form, without division, for any tuple of exponents
`l : Fin a → ℕ` (classically `l j` is a part of a partition plus `j`).
-/

section SchurPolynomial

open _root_.Matrix _root_.Polynomial _root_.Finset _root_.Fin _root_.Matrix.Fin _root_.Lagrange

namespace New.Variety

variable {a : ℕ} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S]
  (r : Fin a → R) (s : Multiset R)

/-- For exponents `l : Fin a → ℕ`, the determinant of the matrix of coefficients of the remainders
of the `X ^ l j` modulo `freeMonic ℤ a`, the generic monic polynomial of degree `a`. It is an
integer polynomial in the `a` generic coefficients. -/
noncomputable def genericSchur : MvPolynomial (Fin a) ℤ :=
  (of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.val).det

/-- Evaluation of an integer polynomial in `a` variables at the coefficients of degree less than `a`
of `∏ (X - t)`, with `t` running over the multiset `s`. Applied to `genericSchur l`, with `s` of
size `a`, it gives the value of the Schur polynomial at the roots. -/
noncomputable def rootCoeffEval : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R :=
  MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i

/-- `rootCoeffEval s`, evaluation at the coefficients of `∏ t ∈ s, (X - t)`, commutes with a ring
homomorphism `f`, applied to the roots. -/
lemma rootCoeffEval_map (f : R →+* S) (q : MvPolynomial (Fin a) ℤ) :
    rootCoeffEval (a := a) (s.map f) q = f (rootCoeffEval s q) := by
  rw [rootCoeffEval, rootCoeffEval, MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom,
    RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  simp [← coeff_map, Polynomial.map_multiset_prod]

/-- The bialternant formula over a domain `R`: the Schur polynomial `genericSchur l`, evaluated at
the coefficients of `∏ (X - r i)`, times the Vandermonde determinant of `r` is the generalised
Vandermonde determinant `det (r i ^ l j)`. -/
lemma rootCoeffEval_genericSchur_mul_det [IsDomain R] :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (vandermonde r).det =
      (of fun i j : Fin a ↦ r i ^ l j).det := by
  -- `φ` specialises the generic monic polynomial `freeMonic ℤ a` to `∏ (X - r k)`, which
  -- vanishes at `r i`; so the remainder of `X ^ l j` takes the value `r i ^ l j` there.
  let p : MonicDegreeEq R a := .mk (nodal univ r) nodal_monic (by simp)
  let φ : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R := (MvPolynomial.mapEquivMonic ℤ R a).symm p
  have hφ : (freeMonic ℤ a).map φ = nodal univ r :=
    congrArg Subtype.val ((MvPolynomial.mapEquivMonic ℤ R a).apply_symm_apply p)
  have hφ_eq : rootCoeffEval (univ.val.map r) = φ := MvPolynomial.algHom_ext fun k ↦ by
    simp [rootCoeffEval, φ, p, MvPolynomial.mapEquivMonic, nodal, ← Fin.prod_ofFn,
      Function.comp_def]
  have h_rem (i j : Fin a) : (X ^ l j %ₘ freeMonic ℤ a).eval₂ φ (r i) = r i ^ l j := by
    rw [eval₂_modByMonic_eq_self_of_root (by simp [eval₂_eq_eval_map, hφ, eval_nodal_at_node]),
      eval₂_X_pow]
  -- Expanding this value in powers of `r i`: the Vandermonde matrix times the matrix of
  -- coefficients of the remainders has entries `r i ^ l j`.
  have h_mul : vandermonde r *
      φ.mapMatrix (of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.val) =
        of fun i j : Fin a ↦ r i ^ l j := by
    ext i j
    rw [of_apply, ← h_rem i j]
    conv_rhs => rw [← sum_modByMonic_coeff (monic_freeMonic ℤ a) (degree_freeMonic ℤ a).le]
    simp [mul_apply, mul_comm, eval₂_finsetSum]
  rw [hφ_eq, genericSchur, mul_comm, AlgHom.map_det, ← det_mul, h_mul]

end New.Variety

end SchurPolynomial

/-! ## Extracting Schur polynomials from vanishing linear forms -/

section SchurExtraction

open _root_.NumberField _root_.Matrix _root_.Submodule _root_.Polynomial _root_.Finset _root_.Lagrange _root_.Multiset _root_.Set _root_.NumberField.Set _root_.SetLike _root_.Fintype

namespace New.Variety

variable {a : ℕ} {ι S K R : Type _} [Fintype S] [Field K] [CommRing R] [Algebra K R]

/-- Lagrange interpolation of `X ^ j`, for `j < a`, at distinct nodes `r₁, …, r_a`, evaluated at a
polynomial `t`. -/
lemma sum_aeval_lagrange_basis_mul_C_pow (r : Fin a ↪ K) (t : K[X]) (j : Fin a) :
    ∑ k : Fin a, aeval t (Lagrange.basis Finset.univ r k) * C (r k) ^ j.val = t ^ j.val := by
  have h_pow : (X : K[X]) ^ j.val = ∑ k, Lagrange.basis univ r k * C (r k) ^ j.val := by
    simpa [mul_comm] using eq_interpolate (f := X ^ j.val) (s := univ) r.injective.injOn (by simp)
  simpa using congrArg (aeval t) h_pow.symm

/-- For distinct `r₁, …, r_a` in a field `K` and exponents `l : Fin a → ℕ`, the identity `∑ᵢ
∏_{k ≠ i} (X rᵢ - r_k) / (rᵢ - r_k) · s_l(r₁, …, X rᵢ, …, r_a) = s_l(r) · ∑ⱼ X ^ l j` holds in
`K[X]`. Here `s_l(r)` is `genericSchur l` evaluated by `rootCoeffEval` at the coefficients of
`∏ (T - r_k)`. This is the determinant of the coefficients of the remainders of the `X ^ l j` modulo
that product, so the exponents `l j` play the role of the alternant exponents `λ_j + a - j` of a
Schur polynomial, not of a partition `λ`. -/
lemma sum_lagrange_smul_rootCoeffEval (l : Fin a → ℕ) (r : Fin a ↪ K) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) •
        rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
          (genericSchur l) =
      C (rootCoeffEval (univ.val.map r) (genericSchur l)) * ∑ j : Fin a, X ^ l j := by
  -- Multiply by the Vandermonde determinant of `r` and use the bialternant formula.
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  -- The image of the bialternant formula under `C`.
  have h_schur : C (rootCoeffEval (univ.val.map r) (genericSchur l)) * (vandermonde (C ∘ r)).det =
      (of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    simpa [← rootCoeffEval_map, Function.comp_def] using
      rootCoeffEval_genericSchur_mul_det l (C ∘ r)
  -- By Lagrange interpolation, the row of `X * r i` is the combination of the rows of the `r k`
  -- with coefficients `basis k (X * r i)`; only `k = i` counts in the determinant.
  have replace_row (i : Fin a) :
      aeval (X * C (r i)) (Lagrange.basis univ r i) • (vandermonde (C ∘ r)).det =
        (vandermonde fun k ↦ (if k = i then X else 1) * C (r k)).det := by
    rw [← det_updateRow_sum _ i fun k ↦ aeval (X * C (r i)) (Lagrange.basis univ r k)]
    congr 1
    ext k j : 1
    by_cases hk : k = i <;> simp [hk, sum_aeval_lagrange_basis_mul_C_pow, Finset.sum_apply]
  -- So each term on the left becomes a generalised Vandermonde determinant with one row changed.
  have h_left (i : Fin a) : aeval (X * C (r i)) (Lagrange.basis univ r i) •
      rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
        (genericSchur l) * (vandermonde (C ∘ r)).det =
      (of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [smul_mul_assoc, ← mul_smul_comm, replace_row, rootCoeffEval_genericSchur_mul_det]
  rw [sum_mul, mul_right_comm, h_schur, Finset.sum_congr rfl fun i _ ↦ h_left i]
  -- It remains to show that the sum of these determinants is `det (r k ^ l j) * ∑ j, X ^ l j`.
  -- Expand the determinants: the term of a permutation `σ` gains the factor `X ^ l j`, `j` the
  -- column used in row `i`, and each `j` occurs once as `i` varies.
  have h_term (σ : Equiv.Perm (Fin a)) (i : Fin a) :
      ∏ j, ((if σ j = i then X else 1) * C (r (σ j))) ^ l j =
        X ^ l (σ.symm i) * ∏ j, C (r (σ j)) ^ l j := by
    simp_rw [mul_pow, prod_mul_distrib]
    simp [← Equiv.eq_symm_apply]
  simp_rw [det_apply', of_apply, h_term]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [← Finset.sum_mul, σ.symm.sum_comp fun j ↦ X ^ l j, mul_assoc, mul_comm]

open _root_.MvPolynomial _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.Finsupp

/-- For a number field `E` and a type `ι`, the doubled coordinate functions `α ↦ σ (2 * α i)` on
`(𝓞 E)^ι`, indexed by the pairs `(i, σ)` of an index `i: ι` and an embedding `σ` of `E` in `ℂ`, are
algebraically independent over `ℂ`. -/
lemma algebraicIndependent_embedding_two_mul {E : Type*} [Field E] [NumberField E] :
    AlgebraicIndependent ℂ fun (p : ι × (E →+* ℂ)) (α : ι → 𝓞 E) ↦ p.2 (2 * α p.1 : 𝓞 E) := by
  -- Write `αᵢ` in an integral basis of `𝓞 E`. A relation `P` becomes a polynomial in the
  -- coordinates that vanishes at all natural numbers, hence is zero; the change of variables is
  -- invertible over `ℂ` because the embedded integral basis `b` is a basis of `(E →+* ℂ) → ℂ`.
  refine algebraicIndependent_iff.2 fun P hP ↦ ?_
  let I : Type _ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Module.Basis I ℂ ((E →+* ℂ) → ℂ) := canonicalEmbedding.latticeBasis E
  -- `coord (i, σ)` is `σ (2 αᵢ)` as a linear form in the coordinates of `αᵢ`.
  let coord : ι × (E →+* ℂ) → MvPolynomial (ι × I) ℂ :=
    fun (i, σ) ↦ 2 • ∑ k : I, .X (i, k) * .C (b k σ)
  have h_nat (z : ι × I → ℕ) : MvPolynomial.aeval (fun p ↦ (z p : ℂ)) (P.bind₁ coord) = 0 := by
    let α (i : ι) : 𝓞 E := ∑ k : I, (z (i, k) : 𝓞 E) * basis E k
    have hPα : MvPolynomial.aeval (fun p : ι × (E →+* ℂ) ↦ p.2 (2 * α p.1 : 𝓞 E)) P = 0 := by
      simpa [comp_aeval_apply] using congrArg (Pi.evalAlgHom ℂ _ α) hP
    have hb (k : I) (σ : E →+* ℂ) : b k σ = σ (basis E k) := by simp [b, I]
    simpa [aeval_bind₁, α, hb, coord, two_mul] using hPα
  have h_zero : P.bind₁ coord = 0 := by
    refine funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose z hz using fun p : ι × I ↦ hx p (Set.mem_univ p)
    simpa [← _root_.funext hz, ← aeval_eq_eval] using h_nat z
  -- To evaluate `P` at `v`, take as coordinates those of `v (i, ·) / 2` in the basis `b`.
  refine MvPolynomial.funext fun v ↦ ?_
  let y (p : ι × I) : ℂ := b.repr (fun σ ↦ v (p.1, σ) / 2) p.2
  have h_coord (p : ι × (E →+* ℂ)) : MvPolynomial.aeval y (coord p) = v p := by
    have h_repr : ∑ k : I, y (p.1, k) * b k p.2 = v p / 2 := by
      simpa [y] using congrFun (b.sum_repr fun σ ↦ v (p.1, σ) / 2) p.2
    simp [coord, two_mul, h_repr]
  simpa [aeval_bind₁, h_coord] using congrArg (MvPolynomial.aeval y) h_zero

/-- Let the functions `c (i, σ) : A → K` be algebraically independent over `K`, let each polynomial
`q σ` have total degree at most `card ι`, and let each multiset `x j σ` have `a` elements. If a
linear form `L` kills the family `j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α * t)` for every `α`,
then it kills `j ↦ ∏_σ rootCoeffEval (x j σ) (q σ)`, where `rootCoeffEval (x j σ)` evaluates at the
coefficients of `∏_{t ∈ x j σ} (X - t)`. -/
lemma map_prod_rootCoeffEval_eq_zero [Fintype ι] {A : Type*} {q : S → MvPolynomial (Fin a) ℤ}
    (h_deg : ∀ σ : S, (q σ).totalDegree ≤ Fintype.card ι) {c : ι × S → A → K}
    (hc : AlgebraicIndependent K c) {J : Type*} {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), (x j σ).card = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0) :
    L (fun j : J ↦ ∏ σ : S, rootCoeffEval (x j σ) (q σ)) = 0 := by
  classical
  -- Let `e σ k` be the signed elementary symmetric functions of `x · σ`, and `M σ` their span.
  -- Comparing coefficients shows that `L` kills `∏ σ, M σ ^ card ι`, and
  -- `rootCoeffEval (x · σ) (q σ)` lies in `M σ ^ card ι`.
  let e (σ : S) (k : Fin a.succ) (j : J) : R := (-1) ^ k.1 * (x j σ).esymm k
  let M (σ : S) : Submodule K (J → R) := span K (.range (e σ))
  -- Vieta's formula at `X = 1` for the multiset `b • x j σ`.
  have vieta (j : J) (σ : S) (b : K) :
      ((x j σ).map fun t ↦ 1 - b • t).prod = ∑ k : Fin a.succ, b ^ k.1 • e σ k j := by
    simpa [e, eval_multiset_prod, sum_range, eval_finsetSum, hx, ← pow_smul_esymm] using
      congrArg (Polynomial.eval 1) ((x j σ).map fun t ↦ b • t).prod_X_sub_X_eq_sum_esymm
  -- Expand the product in `hL`.
  have expand (α : A) :
      L (∑ y : ι × S → Fin a.succ, (∏ p, c p α ^ (y p).1) • ∏ p, e p.2 (y p)) = 0 := by
    rw [← hL α]
    refine congrArg L (_root_.funext fun j ↦ ?_)
    simp_rw [← Algebra.smul_def, vieta, ← prod_prod_type']
    simp [prod_univ_sum, prod_smul]
  -- This is a linear relation between monomials in the `c (i, σ)`, which are linearly
  -- independent; so each coefficient `L (∏ p, e p.2 (y p))` is zero.
  have coeff_zero (y : ι × S → Fin a.succ) : L (∏ p, e p.2 (y p)) = 0 := by
    let expo (y : ι × S → Fin a.succ) : ι × S →₀ ℕ := equivFunOnFinite.symm (Fin.val ∘ y)
    have indep : LinearIndependent K fun y : ι × S → Fin a.succ ↦
        MvPolynomial.aeval c (monomial (expo y) (1 : K)) :=
      ((basisMonomials (ι × S) K).linearIndependent.map_injOn (MvPolynomial.aeval c).toLinearMap
        hc.injOn).comp expo (equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
    refine Fintype.linearIndependent_iff.1 indep (fun y ↦ L (∏ p, e p.2 (y p))) ?_ y
    ext α
    simpa [expo, MvPolynomial.aeval_monomial, mul_comm] using expand α
  -- The products `∏ p, e p.2 (y p)` span `∏ σ, M σ ^ card ι`.
  have le_ker : ∏ σ : S, ∏ _ : ι, M σ ≤ L.ker := by
    rw [← prod_prod_type_right' fun (_ : ι) (σ : S) ↦ M σ]
    simpa [M, prod_span, span_le, ← image_fintype_prod_pi, ← range_piMap,
      range_subset_iff] using coeff_zero
  -- A monomial of `q σ` is evaluated to a product of at most `card ι` coefficients of
  -- `∏ (X - t)`, which are the `e σ k`; pad with `e σ 0 = 1`.
  have eval_mem (σ : S) : (fun j ↦ rootCoeffEval (x j σ) (q σ)) ∈ ∏ _ : ι, M σ := by
    have one_le_M : 1 ≤ M σ :=
      one_le.2 (subset_span ⟨0, _root_.funext fun j ↦ by simp [e, Multiset.esymm]⟩)
    have eval_eq : (fun j ↦ rootCoeffEval (x j σ) (q σ)) =
        ∑ d ∈ (q σ).support, (q σ).coeff d • ∏ k : Fin a, e σ k.castSucc.rev ^ d k := by
      ext j
      simp [rootCoeffEval, aeval_eq_eval₂Hom, eval₂_eq', prod_X_sub_C_coeff, hx, e]
    rw [eval_eq, Finset.prod_const, Finset.card_univ]
    refine sum_mem fun d hd ↦ zsmul_mem ?_ _
    have monomial_mem : ∏ k : Fin a, e σ k.castSucc.rev ^ d k ∈ M σ ^ ∑ k, d k := by
      simpa using prod_pow_mem_graded (fun m : ℕ ↦ M σ ^ m) 1 (fun k : Fin a ↦ e σ k.castSucc.rev) d
        (by simp [M, mem_span_of_mem])
    exact pow_le_pow_right' one_le_M
      (by simpa [sum_fintype] using (le_totalDegree hd).trans (h_deg σ)) monomial_mem
  simpa [prod_fn] using le_ker
    (Finset.prod_hom_rel (r := fun f N ↦ f ∈ N) ⟨1, by simp⟩ fun σ _ _ ↦ mul_mem_mul (eval_mem σ))

end New.Variety

end SchurExtraction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space, linear systems and projective embeddings, with Segre and Veronese

This file treats projective space `New.ProjSpace ι = Proj ℤ[X i]` and maps to it through ring-valued
points. A linear system (`New.LineBundle.IsLinearSystem`) is a line bundle given by a cover `U i`
and functions `g i j`. Each `g i j` is regular on all of `U i` and plays the part of `s j / s i`. A
projective embedding is a linear system `L` on `X` with a proper morphism `s : X ⟶ S`. In it, two
points of one chart with the same coordinates and the same image in `S` are equal. The file shows
that such embeddings determine morphisms and pass to closed subschemes and composites.

## Main definitions and results

* `New.ProjSpace.hyperplaneBundle`, `New.ProjSpace.isLinearSystem_hyperplaneBundle`: the standard
  charts with `g i j = X j / X i` form a linear system.
* `New.LineBundle.IsHomogeneousCoords`: homogeneous coordinates of a point. Under a projective
  embedding, a point that lies in some chart is determined by its coordinates and its image in the
  base (`New.LineBundle.IsProjEmbedding.eq_of_isHomogeneousCoords`). A vector with a unit entry is a
  vector of coordinates of some point of projective space
  (`New.ProjSpace.exists_isHomogeneousCoords`).
* `New.LineBundle.IsProjEmbedding`, `New.isProjEmbedding_projSpace`: projective embeddings, by
  linear systems that separate points. Projective space over a base, with a finite index set, is
  one.
* `New.LineBundle.exists_picClass_eq_pull_hyperplane`,
  `New.LineBundle.IsLinearSystem.exists_hom_projSpace`: finite families of sections without common
  zero, and finite linear systems, come from maps to projective space.
* `New.LineBundle.IsProjEmbedding.exists_isClosedImmersion`: for finite `ι`, an embedding is a
  closed immersion into ℙ^ι × S.
* `New.LineBundle.isProjEmbedding_pi` (Segre), `New.LineBundle.IsProjEmbedding.pow` (Veronese): a
  proper scheme with finitely many jointly separating maps to embedded schemes embeds, and the
  `m`-th tensor power of a projective embedding is one for `m ≠ 0`.

Notions from other files:
* `New.PointFn`: a function on ring-valued points of X attaches an element of A to every point Spec
  A → X, for every ring A, with no compatibility required. It is regular on an open U if its value
  at Spec φ ≫ t is φ of its value at t, for every t landing in U and every ring map φ.
* `New.LineBundle.IsSection`: the family (s_i) is a global section of L: each s_i is regular on U_i,
  and s_i = g_ij s_j at points landing in U_i and U_j.
* `New.LandsIn`: the morphism t : Y → X lands in the open U, that is, t⁻¹U is all of Y.
* `New.PointFn.ofSection`: a section s over U as a function on ring-valued points: its value at t :
  Spec A → X is t*s in A if t lands in U, and 0 otherwise.
-/

noncomputable section

namespace New

/-! ## Projective space, homogeneous coordinates and linear systems -/

section ProjectiveSpace

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.Finset _root_.AlgebraicGeometry.Proj _root_.Int _root_.Finset.Int _root_.Algebra _root_.CategoryTheory.Algebra _root_.CommRingCat _root_.IsLocalization _root_.MvPolynomial _root_.HomogeneousLocalization _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod _root_.Ring

variable {X Y S : Scheme}
  {ι κ : Type}
  {A : CommRingCat}
  {i j k l : ι}
  {t : Spec A ⟶ X}
  {v : ι → A}
  {p : Y ⟶ X}
  {s : X ⟶ S}

attribute [local instance] gradedAlgebra

/-- Port shim: the degree-zero part of `ℤ[X i]` is a scalar tower over `ℤ`, an instance the older
Mathlib does not find. -/
instance instIsScalarTowerIntGradeZero (ι : Type) :
    IsScalarTower ℤ (homogeneousSubmodule ι ℤ 0) (MvPolynomial ι ℤ) := ⟨fun n x y ↦ by
  change ((n • x : homogeneousSubmodule ι ℤ 0) : MvPolynomial ι ℤ) * y = n • ((x : MvPolynomial ι ℤ) * y)
  rw [AddSubgroupClass.coe_zsmul, smul_mul_assoc]⟩

/-! ### Projective space and its charts -/

end ProjectiveSpace

/-!
## Properties of projective embeddings

`New.LineBundle.IsProjEmbedding L s` says three things. The line bundle `L` on `X` is a linear
system, so that `L.transition i j` is the affine coordinate `x_j / x_i` on the chart `L.opens i`.
The morphism `s : X ⟶ S` is proper. Two ring-valued points of one chart with the same coordinates
and the same image in `S` are equal.

* `New.LineBundle.IsProjEmbedding.exists_affine_chart`: over an affine base the charts are affine,
  with coordinate rings generated by the coordinates.
-/

end New

/-!
## Tensor products and powers of line bundles

`New.LineBundle` is a line bundle given by a cover with a cocycle. `New.LineBundle.picClass` is its
class in the Picard group, written additively.

* `New.LineBundle.pi`, `New.LineBundle.pow`: the product of a family, and the `m`-th power, indexed
  by tuples.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.DenseComplexPoints
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense families of complex points: reduced closures, separation of maps, and arcs

Identities between functions or morphisms on a reduced scheme can be checked on a dense family of
complex points. `New.IsDenseFamily ξ` says that the points `ξ z : Spec ℂ ⟶ X` have dense image, and
`New.IsSeparatingFamily ξ` says that moreover `X` is reduced. Every family of complex points factors
through its reduced closure, on which it is separating.

## Main definitions and results

* `New.exists_reduced_closure`: any family of complex points of `X` factors through a closed
  subscheme in which it is `New.IsSeparatingFamily`, namely the reduced closure.
* `New.IsSeparatingFamily.pointFn_ext`, `New.IsSeparatingFamily.hom_ext`: regular functions, and
  morphisms over `S` to a scheme separated over `S`, that agree at the points are equal.
* `New.IsSeparatingFamily.exists_map_of_coords`: if a linear system on `X` gives the points `e z`
  the same coordinates as a projective embedding of `G` gives points `p z`, then it comes from a
  morphism `X ⟶ G` that sends `e z` to `p z`.
* `New.exists_valuative_arc_of_isDenseFamily` joins any point of a locally noetherian scheme with
  finitely many dense complex points to one of them by an arc `Spec V → S`, with `V` the ring of a
  valuation of `ℂ` in `ℝ≥0`.

Notions from other files:
* `New.PointFn X`: rules that attach an element of `A` to every ring-valued point `Spec A ⟶ X`.
  It is regular on `U` (`IsRegularOn`) if, at points landing in `U`, it commutes with ring maps.
* `New.LineBundle X ι`: an open cover `U_i` of `X` with transition functions `g_ij`.
* `New.LineBundle.IsHomogeneousCoords`: `v` is a vector of homogeneous coordinates of the point `t`,
  that is, `t` lands in `U_j` exactly when `v_j` is a unit, and then `g_jk(t) = v_k / v_j`.
* `New.LineBundle.IsLinearSystem`: the data of a map to projective space, the model being
  `g_ij = s_j / s_i` on `U_i = {s_i ≠ 0}` for sections `s_i` without common zero.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper `X ⟶ S` for which points in one
  chart with the same affine coordinates and the same image in `S` are equal.
-/

/-! ## Reduced closures of families of complex points -/

section ReducedClosure

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData _root_.IsLocalRing

/-- Let `i : Y ⟶ Z` be a closed immersion and `f : X ⟶ Z` with `X` reduced. If the preimage under
`f` of the image of `i` is dense in `X`, then `f` factors through `i`. -/
lemma New.exists_lift_of_dense_preimage {X Y Z : Scheme} [IsReduced X] (i : Y ⟶ Z)
    [IsClosedImmersion i] (f : X ⟶ Z) (h_dense : Dense (f ⁻¹' Set.range i)) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  -- The pull-back of the ideal of `i` has closed support containing a dense set, hence full
  -- support, so it is zero as `X` is reduced. Thus `f` kills the ideal of `i`.
  have h_supp : (i.ker.comap f).support = ⊤ := by
    ext x
    simp [i.support_ker, f.continuous.closure_preimage_subset _ (h_dense x)]
  have h_ker : i.ker ≤ f.ker := by simpa using (map_gc f).le_u (support_eq_top_iff.1 h_supp).le
  exact ⟨_, IsClosedImmersion.lift_fac i f h_ker⟩

end ReducedClosure

/-! ## Functions and morphisms on reduced schemes determined by dense points -/

/-! ## Arcs from dense complex points to arbitrary points -/

section ArcExistence

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme _root_.Set _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.IsLocalRing _root_.MvPolynomial _root_.IsLocalization.AtPrime _root_.CommRingCat _root_.ValuativeRel _root_.Valuation _root_.IsIntegrallyClosed _root_.LocalSubring

/-- The extension of a prime ideal of `A` to a polynomial ring over `A` is prime. -/
lemma New.isPrime_map_C_mvPolynomial {A σ : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] :
    (p.map (C : A →+* MvPolynomial σ A)).IsPrime := by
  -- It is the kernel of the map to the polynomial ring over the domain `A ⧸ p`.
  rw [← p.mk_ker, ← ker_map]
  exact RingHom.ker_isPrime _

/-- A prime of a noetherian ring that is minimal over one element extends to a prime of height at
most one in a polynomial ring in finitely many variables. -/
lemma New.height_map_C_le_one {A σ : Type*} [CommRing A] [IsNoetherianRing A] [Finite σ] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    (p.map (C : A →+* MvPolynomial σ A)).height ≤ 1 := by
  obtain ⟨⟨hp_prime, hxp⟩, hp_min⟩ := hp
  have : Nontrivial A := (Ideal.Quotient.mk p).domain_nontrivial
  -- The extension is minimal over `x`, so Krull's principal ideal theorem applies.
  have h_min : p.map (C : A →+* MvPolynomial σ A) ∈ ((span {x}).map C).minimalPrimes :=
    ⟨⟨isPrime_map_C_mvPolynomial p, map_mono hxp⟩, fun J ⟨hJ_prime, hxJ⟩ hJp ↦
      map_le_of_le_comap (hp_min ⟨hJ_prime.comap C, le_comap_of_map_le hxJ⟩
        ((comap_mono hJp).trans_eq p.comap_map_eq_self_of_faithfullyFlat))⟩
  exact height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h_min

/-- Let `p` be a prime of a noetherian domain `A` that is minimal over one element. A nonzero prime
`J` of a polynomial ring over `A` that lies in the extension of `p` equals that extension. -/
lemma New.eq_map_C_of_ne_bot_of_le_map_C {A σ : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {x : A} {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes)
    {J : Ideal (MvPolynomial σ A)} [J.IsPrime] (hJ_ne : J ≠ ⊥) (hJ_le : J ≤ p.map C) :
    J = p.map C := by
  -- In the finitely many variables of a nonzero `w ∈ J`, the prime `J` cuts out a nonzero prime
  -- `J'` inside the extension of `p`, which has height at most one; so the two are equal.
  obtain ⟨w, hw_mem, hw_ne⟩ := J.ne_bot_iff.1 hJ_ne
  obtain ⟨n, u, hu, w, rfl⟩ := w.exists_fin_rename
  let J' : Ideal (MvPolynomial (Fin n) A) := J.comap (rename u)
  have h_le : J' ≤ p.map C := by
    refine fun a ha ↦ mem_map_C_iff.2 fun m ↦ ?_
    rw [← coeff_rename_mapDomain u hu]
    exact mem_map_C_iff.1 (hJ_le (mem_comap.1 ha)) _
  have h_ne_bot : J' ≠ ⊥ := J'.ne_bot_iff.2 ⟨w, mem_comap.2 hw_mem, ne_zero_of_map hw_ne⟩
  have : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have := isPrime_map_C_mvPolynomial (σ := Fin n) p
  have h_eq : J' = p.map C := J'.eq_of_le_of_height_le h_le
    ((height_map_C_le_one hp).trans (by simpa [Order.one_le_iff_ne_zero] using h_ne_bot))
  refine hJ_le.antisymm (map_le_of_le_comap fun a ha ↦ ?_)
  simpa [J'] using h_eq.ge (mem_map_of_mem C ha)

/-- Let `V` be a valuation subring of a field in which every nonzero prime ideal contains the
maximal ideal. Then the valuation of `V` is archimedean: every value is bounded by a
power of any value above one. -/
lemma New.exists_valuation_le_pow_of_maximalIdeal_le {K : Type*} [Field K] (V : ValuationSubring K)
    (hV : ∀ J : Ideal V, J.IsPrime → J ≠ ⊥ → maximalIdeal V ≤ J) (z : K)
    {y : K} (hy : 1 < V.valuation y) :
    ∃ n : ℕ, V.valuation z ≤ V.valuation y ^ n := by
  -- The element `y⁻¹` lies in the maximal ideal, so a power of it lies in the nonzero ideal `I` of
  -- denominators of `z`.
  let I : Ideal V := (1 : Submodule V K).comap (LinearMap.toSpanSingleton V K z)
  have h_mem_iff (a : V) : a ∈ I ↔ ∃ w : V, (w : K) = a * z := by simp [I, Algebra.smul_def]
  obtain ⟨⟨c, hc⟩, w₀, hw₀⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors V) z
  have hI_ne : I ≠ ⊥ := I.ne_bot_iff.2
    ⟨c, (h_mem_iff c).2 ⟨w₀, by simpa [Algebra.smul_def] using hw₀⟩, nonZeroDivisors.ne_zero hc⟩
  have h_rad : maximalIdeal V ≤ I.radical := by
    rw [radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJ⟩ ↦ hV J hJ (ne_bot_of_le_ne_bot hI_ne hIJ)
  obtain ⟨hy_mem, hy_max⟩ := V.mem_nonunits_iff_exists_mem_maximalIdeal.1
    (show y⁻¹ ∈ V.nonunits by simpa [V.mem_nonunits_iff] using inv_lt_one_of_one_lt₀ hy)
  obtain ⟨n, hn⟩ := mem_radical_iff.1 (h_rad hy_max)
  -- So `w = y⁻¹ ^ n * z` lies in `V`, that is, `y ^ n` divides `z` over `V`.
  obtain ⟨w, hw⟩ : ∃ w : V, (w : K) = y⁻¹ ^ n * z := by simpa using (h_mem_iff _).1 hn
  have hy_ne : y ≠ 0 := V.valuation.pos_iff.1 (zero_lt_one.trans hy)
  have h_dvd : (w : K) * y ^ n = z := by simp [hw, field]
  exact ⟨n, ((V.valuation_le_iff z (y ^ n)).2 ⟨w, h_dvd⟩).trans_eq (map_pow _ y n)⟩

/-- A valuation subring `V` of a field, in which every prime ideal with a nonzero element `c`
contains the maximal ideal, is the ring of a valuation with values in `ℝ≥0`. -/
lemma New.exists_nnreal_valuation {K : Type*} [Field K] (V : ValuationSubring K)
    (hV : ∀ J : Ideal V, J.IsPrime → ∀ c ∈ nonZeroDivisors V, c ∈ J → maximalIdeal V ≤ J) :
    ∃ v : Valuation K NNReal, v.valuationSubring = V := by
  -- The canonical valuation of the valuative relation of `V` is equivalent to that of `V`.
  let : ValuativeRel K := ofValuation V.valuation
  have : V.valuation.Compatible := .ofValuation V.valuation
  have h_equiv : (valuation K).IsEquiv V.valuation := isEquiv _ _
  have h_prime (J : Ideal V) (hJ : J.IsPrime) (hJ_ne : J ≠ ⊥) : maximalIdeal V ≤ J :=
    let ⟨c, hc_mem, hc_ne⟩ := J.ne_bot_iff.1 hJ_ne
    hV J hJ c (mem_nonZeroDivisors_of_ne_zero hc_ne) hc_mem
  have h_arch : MulArchimedean (ValueGroupWithZero K) := by
    refine ⟨valuation_surjective.forall₂.2 fun z y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ :=
      exists_valuation_le_pow_of_maximalIdeal_le V h_prime z (h_equiv.one_lt_iff_one_lt.1 hy)
    exact ⟨n, by rwa [← map_pow, h_equiv.le_iff_le, map_pow]⟩
  -- An archimedean value group has rank at most one, that is, it embeds in `ℝ≥0` by some `g`.
  obtain ⟨g, hg⟩ : IsRankLeOne K := isRankLeOne_iff_mulArchimedean.2 h_arch
  refine ⟨(valuation K).map g hg.monotone, ?_⟩
  rw [(isEquiv_iff_valuationSubring _ _).1
    ((isEquiv_map_self_of_strictMono g hg).trans h_equiv),
    V.valuationSubring_valuation]

/-- Blowing up inside a valuation ring. Let `O ⟶ W` be a local map from a noetherian local ring to
a valuation ring. Then `W` has a noetherian `O`-subalgebra `A` with a prime `p` that is minimal
over one element and lies over the maximal ideal of `O`. -/
lemma New.exists_subalgebra_minimalPrimes_span_singleton (O W : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CommRing W] [IsDomain W] [ValuationRing W] [Algebra O W]
    [IsLocalHom (algebraMap O W)] :
    ∃ (A : Subalgebra O W) (x : A) (p : Ideal A), IsNoetherianRing A ∧
      p ∈ (span {x} : Ideal A).minimalPrimes ∧ maximalIdeal O ≤ p.comap (algebraMap O A) := by
  obtain ⟨r, hr⟩ := (maximalIdeal O).fg_of_isNoetherianRing
  -- Divisibility in `W` is total, so one element `x` of the maximal ideal divides all its
  -- generators; `A` is generated by the quotients `k y = y / x`, so the maximal ideal becomes
  -- principal in `A`.
  have h_total : Std.Total fun a b : W ↦ b ∣ a := ⟨fun a b ↦ ValuationRing.dvd_total b a⟩
  obtain ⟨⟨x, hx_mem⟩, hx⟩ : ∃ x : (maximalIdeal O : Set O),
      ∀ y : r, ∃ c : W, algebraMap O W y = algebraMap O W x * c :=
    (h_total.directed fun y : (maximalIdeal O : Set O) ↦ algebraMap O W y).finite_le
      (inclusion (subset_span.trans hr.le))
  choose k hk using hx
  let A : Subalgebra O W := (aeval (R := O) k).range
  have hx_nonunit : ¬IsUnit (algebraMap O A x) := fun h_unit ↦
    notMem_maximalIdeal.2 (isUnit_of_map_unit (algebraMap O W) x (h_unit.map A.val)) hx_mem
  obtain ⟨p, hp⟩ := nonempty_minimalPrimes (span_singleton_ne_top hx_nonunit)
  have h_dvd (y : r) : algebraMap O A x ∣ algebraMap O A y :=
    ⟨⟨k y, X y, aeval_X k y⟩, Subtype.ext (hk y)⟩
  -- `A` is noetherian as the image of a polynomial ring in finitely many variables over `O`.
  refine ⟨A, algebraMap O A x, p, inferInstance, hp, ?_⟩
  exact hr.ge.trans <| span_le.2 fun y hy ↦
    Ideal.IsMinimalPrime.le hp (mem_span_singleton.2 (h_dvd ⟨y, hy⟩))

/-- Let `e` identify a ring `R` with a subring of a field `K`. Every prime `P` of `R` is the centre
of a valuation subring `U` of `K` that contains `R`. -/
lemma New.exists_valuationSubring_comap_maximalIdeal_eq {R K : Type*} [CommRing R] [Field K]
    {B : Subring K} (e : R ≃+* B) (P : Ideal R) [P.IsPrime] :
    ∃ (U : ValuationSubring K) (f : R →+* U),
      (∀ a : R, (f a : K) = e a) ∧ (maximalIdeal U).comap f = P := by
  -- `U` dominates the localisation `L` of `B` at the image of `P`.
  let L : LocalSubring K := LocalSubring.ofPrime B (P.map e)
  obtain ⟨U, hU, hU_local⟩ := L.exists_le_valuationSubring
  let f : R →+* U := (Subring.inclusion hU).comp ((algebraMap B L.toSubring).comp e.toRingHom)
  -- The maximal ideal of `U` meets `B` in the image of `P`, as `U` dominates `L`.
  refine ⟨U, f, fun _ ↦ rfl, ext fun a ↦ ?_⟩
  calc f a ∈ maximalIdeal U
      ↔ algebraMap B L.toSubring (e a) ∈ maximalIdeal L.toSubring :=
        map_mem_nonunits_iff (Subring.inclusion hU) _
    _ ↔ e a ∈ P.map e := to_map_mem_maximal_iff _ _ (e a)
    _ ↔ a ∈ P := apply_mem_of_equiv_iff

/-- Let `A` be a noetherian subring of a field `K` and `p` a prime of `A` that is minimal over one
element. Then `A` lies in the ring of a valuation `v` of `K` with values in `ℝ≥0`, in such a way
that `p` lies in the maximal ideal. -/
lemma New.exists_nnreal_valuation_le_comap_maximalIdeal {A : Type*} (K : Type*) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K] [FaithfulSMul A K] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    ∃ (v : Valuation K NNReal) (ψ : A →+* v.valuationSubring),
      (∀ a : A, (ψ a : K) = algebraMap A K a) ∧ p ≤ (maximalIdeal v.valuationSubring).comap ψ := by
  -- Adjoin a transcendence basis `t`, take a valuation ring `U` with centre the extension of `p`,
  -- and localise at a prime `q` minimal over `p`. The result `V` has rank at most one.
  have hp_prime : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A K
  let P : Ideal (MvPolynomial t A) := p.map C
  have hP_prime : P.IsPrime := isPrime_map_C_mvPolynomial p
  let e : MvPolynomial t A ≃+* (Algebra.adjoin A (range (Subtype.val : t → K))).toSubring :=
    ht.1.aevalEquiv.toRingEquiv
  obtain ⟨U, f, hf, h_centre⟩ := exists_valuationSubring_comap_maximalIdeal_eq e P
  obtain ⟨q, ⟨⟨hq_prime, hPq⟩, hq_min⟩, hq_le⟩ :
      ∃ q ∈ (P.map f).minimalPrimes, q ≤ maximalIdeal U :=
    exists_minimalPrimes_le (map_le_of_le_comap h_centre.ge)
  let V : ValuationSubring K := U.ofPrime q
  let g : MvPolynomial t A →+* V := (algebraMap U V).comp f
  have hg (a : MvPolynomial t A) : (g a : K) = e a := hf a
  let : Algebra (MvPolynomial t A) V := g.toAlgebra
  -- Every prime of `V` with a nonzero element contains the maximal ideal `q V`.
  have h_rank (J : Ideal V) (hJ : J.IsPrime) (c : V) (hc : c ∈ nonZeroDivisors V)
      (hcJ : c ∈ J) : maximalIdeal V ≤ J := by
    rw [← map_eq_maximalIdeal q V, map_le_iff_le_comap]
    -- The ideals of the valuation ring `U` are totally ordered, so we may assume `J ∩ U ≤ q`.
    obtain hqJ | hJq : q ≤ J.comap (algebraMap U V) ∨ J.comap (algebraMap U V) ≤ q :=
      (ValuationRing.le_total_ideal U).total _ _
    · exact hqJ
    -- As `K` is algebraic over the polynomial ring, `c` divides a polynomial `w ≠ 0`.
    have hc_alg : IsAlgebraic (MvPolynomial t A) c :=
      (ht.isAlgebraic.isAlgebraic (c : K)).of_ringHom_of_comp_eq _ _ e.surjective
        V.subtype_injective (RingHom.ext fun a ↦ (hg a).symm)
    obtain ⟨w, hw_ne, hcw⟩ : ∃ w : MvPolynomial t A, w ≠ 0 ∧ c ∣ g w :=
      hc_alg.exists_nonzero_dvd hc
    have h_comap : J.comap g = (J.comap (algebraMap U V)).comap f := (comap_comap _ _).symm
    have hJP : J.comap g ≤ P :=
      h_comap.trans_le ((comap_mono (hJq.trans hq_le)).trans_eq h_centre)
    have hJ_eq : J.comap g = P := eq_map_C_of_ne_bot_of_le_map_C hp
      ((J.comap g).ne_bot_iff.2 ⟨w, mem_of_dvd J hcw hcJ, hw_ne⟩) hJP
    -- So `J ∩ U` contains the extension of `p`, and `q` is minimal among such primes.
    have hPJ : P.map f ≤ J.comap (algebraMap U V) :=
      map_le_iff_le_comap.2 (hJ_eq.ge.trans_eq h_comap)
    exact hq_min ⟨hJ.comap _, hPJ⟩ hJq
  obtain ⟨v, hv⟩ := exists_nnreal_valuation V h_rank
  refine ⟨v, ?_⟩
  rw [hv]
  refine ⟨g.comp C, fun a ↦ (hg (C a)).trans (aeval_C _ a), fun a ha ↦ ?_⟩
  exact (under_maximalIdeal V q).ge (hPq (mem_map_of_mem f (mem_map_of_mem C ha)))

end ArcExistence
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.IndexOfProduct
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The index of a product of subgroups is the product of the indices

One lemma of group theory, `New.Seesaw.index_pi_univ`: in a finite product of groups, the index of a
product of subgroups is the product of their indices (an infinite index is read as `0`).

## Relation to the literature

Known result: the index of a product of subgroups in a finite product of groups is the product of
the indices. Mathlib's `Subgroup.index_pi` is the case where all the factors are the same group.
-/

/-- In a finite product of groups `G i`, the index of the product `∏ i, H i` of subgroups
`H i ≤ G i` is the product of the indices of the `H i`. An infinite index is read as `0`. -/
lemma New.Seesaw.index_pi_univ {I : Type*} {G : I → Type*} [Fintype I] [∀ i : I, Group (G i)]
    (H : ∀ i : I, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i : I, (H i).index := by
  -- The cosets of a product subgroup are the tuples of cosets.
  have cosets : (∀ i : I, G i ⧸ H i) ≃ (∀ i : I, G i) ⧸ Subgroup.pi Set.univ H :=
    (Setoid.piQuotientEquiv fun i : I ↦ QuotientGroup.leftRel (H i)).trans
      (Quotient.congrRight fun x y ↦ by rw [QuotientGroup.leftRel_pi H])
  simp only [Subgroup.index_eq_card]
  rw [← Nat.card_congr cosets, Nat.card_pi]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.Eigenvalues
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenvalues: traces of powers, common eigenvectors, Amitsur's theorem, Sylvester's law

This file collects linear algebra on eigenvalues and characteristic polynomials. It expresses traces
of powers and determinants such as `det (1 - c N)` through the roots of the characteristic
polynomial.

## Main definitions and results

* `New.exists_eigenvector_of_commute`: common eigenvectors of endomorphisms that preserve a
  finite-dimensional subspace `S` and commute on it, over an algebraically closed field.
* `New.exists_eigenvector_of_trace_mul_eq`: if twisted traces of a commuting family `A'` are
  proportional to traces of a commuting family `A`, a generalised eigensystem of `A` on which one
  operator has non-zero trace extends to an eigensystem of `A'` that is invariant under the twist.
* `New.amitsur_charpoly_mem_of_span` (Amitsur): for an algebra map to matrices, it suffices to check
  on a spanning set that the coefficients of the characteristic polynomials lie in the base ring.
  The proof works with det (1 - t ρ(w)) modulo a power of t and factors 1 - t ρ(w) step by step.
* `New.isConj_diagonal_of_isRoot_charpoly`: a complex square matrix whose characteristic polynomial
  vanishes at pairwise distinct numbers x_i, one for each index i, is conjugate to the diagonal
  matrix with entries x_i.
* `New.sylvester_law_of_inertia`: Sylvester's law of inertia for sign matrices.

## Relation to the literature

Known result: Amitsur's theorem that integral characteristic polynomials on a spanning set give them
on the whole algebra. It is a consequence of Amitsur's formula for the characteristic polynomial of
a sum of matrices. Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices,
Linear and Multilinear Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of
pseudocharacters of a profinite group and pseudorepresentations over arbitrary rings, LMS Lecture
Note Ser. 414 (2014), (1.5).
-/

/-! ## Traces of powers as power sums of eigenvalues -/

section PowerSums

open _root_.Matrix _root_.Polynomial _root_.IsAlgClosed

namespace New

variable {k n : Type*} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] (A : Matrix n n k)

/-- For a square matrix A over an algebraically closed field and a polynomial q, det q(−A) is
the product of q(−x) over the roots x of the characteristic polynomial of A, counted with
multiplicity. -/
lemma det_aeval_neg_eq_prod_roots (q : k[X]) :
    (aeval (-A) q).det = (A.charpoly.roots.map fun a : k ↦ q.eval (-a)).prod := by
  -- `q` is a product of constants and of factors `X + C a`; both sides are multiplicative in `q`.
  have hq : q ∈ Submonoid.closure ({C a | a : k} ∪ {X + C a | a : k}) := splits q
  refine Submonoid.closure_induction_left ?_ ?_ hq
  · simp
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) r - hr
    · -- A constant `a` contributes `a ^ card n` to both sides.
      simp [hr, card_roots_eq_natDegree, algebraMap]
    · -- `X + C a` contributes `det (a - A)`, the value at `a` of the characteristic polynomial.
      simp [hr, ← (splits _).eval_eq_prod_roots_of_monic, charpoly_monic, neg_add_eq_sub,
        eval_charpoly, algebraMap]

/-- Over an algebraically closed field, the trace of A^m is the sum of the m-th powers of the
roots of the characteristic polynomial of A, counted with multiplicity. -/
lemma trace_pow_eq_sum_roots (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map fun a : k ↦ a ^ m).sum := by
  -- The roots of the characteristic polynomial of `A ^ m` are the `m`-th powers of those of `A`.
  have h_charpoly :
      (A ^ m).charpoly = ((A.charpoly.roots.map (· ^ m)).map fun a ↦ X - C a).prod := by
    refine Polynomial.funext fun x ↦ ?_
    -- At `-A` the polynomial `C x - (-X) ^ m` is `x - A ^ m`; at `-a` it is `x - a ^ m`.
    have h_det := det_aeval_neg_eq_prod_roots A (C x - (-X) ^ m)
    simpa [eval_charpoly, eval_multiset_prod, algebraMap_eq_diagonal, Pi.algebraMap_def] using h_det
  rw [trace_eq_sum_roots_charpoly, h_charpoly, roots_multiset_prod_X_sub_C]

/-- Over an algebraically closed field of characteristic 0, if tr A^m = tr B^m + ∑_{e∈S} α_e^m
for all m ≥ 0, with S finite, then the characteristic polynomial of A is that of B times
∏_{e∈S} (X − α_e). -/
lemma charpoly_eq_mul_of_trace_pow_add [CharZero k] {r ι : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r k} (S : Finset ι) (α : ι → k)
    (h_trace : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace + ∑ e ∈ S, α e ^ m) :
    A.charpoly = B.charpoly * ∏ e ∈ S, (X - C (α e)) := by
  classical
  -- The characters `m ↦ a ^ m` of `ℕ` are linearly independent (Dedekind), also over `ℕ`.
  have h_indep : LinearIndependent ℕ fun a : k ↦ ⇑(powersHom k a) :=
    ((linearIndependent_monoidHom _ k).comp _ (powersHom k).injective).restrict_scalars' ℕ
  -- Hence a multiset is determined by its power sums: read the multiplicities as coefficients.
  have eq_of_sum_pow (s t : Multiset k)
      (hst : ∀ m : ℕ, (s.map fun a ↦ a ^ m).sum = (t.map fun a ↦ a ^ m).sum) : s = t :=
    Multiset.toFinsupp.injective (h_indep (funext fun m ↦ by
      simpa [Finsupp.linearCombination, Finsupp.sum, Finset.sum_multiset_map_count] using
        hst m.toAdd))
  have h_roots : A.charpoly.roots = B.charpoly.roots + S.val.map α := by
    refine eq_of_sum_pow _ _ fun m ↦ ?_
    simpa [← trace_pow_eq_sum_roots, Multiset.map_map] using h_trace m
  -- A characteristic polynomial is monic and splits, so its roots determine its values.
  refine Polynomial.funext fun x ↦ ?_
  simp [eval_prod, (splits _).eval_eq_prod_roots_of_monic, charpoly_monic, h_roots]

end New

end PowerSums

/-- For a square matrix N over an algebraically closed field and a scalar c, det (1 − c N) is the
product of 1 − c x over the roots x of the characteristic polynomial of N, counted with
multiplicity. -/
lemma New.det_one_sub_smul_eq_prod_roots_of_isAlgClosed {k ι : Type*} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] (N : Matrix ι ι k) (c : k) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : k ↦ 1 - c * x).prod := by
  -- Evaluate the polynomial `1 + c X` at `-N` and at `-x`.
  simpa [sub_eq_add_neg] using (det_aeval_neg_eq_prod_roots N (1 + c • Polynomial.X) :)

/-- For a complex square matrix N and a complex number c, det (1 − c N) is the product of 1 − c x
over the roots x of the characteristic polynomial of N, counted with multiplicity. -/
lemma New.det_one_sub_smul_eq_prod_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ)
    (c : ℂ) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : ℂ ↦ 1 - c * x).prod :=
  det_one_sub_smul_eq_prod_roots_of_isAlgClosed N c

/-! ## The trace of an idempotent matrix -/

/-- The trace of an idempotent matrix over a field is its rank. -/
lemma New.trace_eq_rank_of_isIdempotentElem {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    {p : Matrix n n k} (hp : IsIdempotentElem p) : p.trace = p.rank := by
  -- `p` is a projection, so its trace is the dimension of its range.
  rw [← p.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (hp.map Matrix.toLinAlgEquiv')).trace

/-! ## Sorting by adjacent swaps and common eigenvectors -/

section CommonEigenvectors

/-- Sorting by adjacent swaps: let `P` hold for some permutation, and pass from `σ` to `σ * (i j)`
whenever `j = i + 1` and `f (σ i) < f (σ j)`. Then `P σ` holds for some `σ` with `f ∘ σ`
non-increasing. -/
lemma New.exists_antitone_of_swap {α : Type*} {N : ℕ} [LinearOrder α] (f : Fin N → α)
    (P : Equiv.Perm (Fin N) → Prop) (h_exists : ∃ σ : Equiv.Perm (Fin N), P σ)
    (h_swap : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N), i ⋖ j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm (Fin N), P σ ∧ Antitone (f ∘ σ) := by
  -- Among the permutations with `P` take one for which `f ∘ σ` is lexicographically largest.
  obtain ⟨τ, hτ, τ_max⟩ : ∃ τ, P τ ∧ ∀ σ, P σ → toLex (f ∘ σ) ≤ toLex (f ∘ τ) :=
    Set.exists_max_image P _ Subtype.finite h_exists
  refine ⟨τ, hτ, (antitone_iff_forall_covBy _).2 fun i j hij ↦ le_of_not_gt fun hlt ↦ ?_⟩
  -- Swapping an increasing pair of neighbours `i`, `j` would give a larger one: the two agree
  -- before `i`.
  have larger : toLex (f ∘ τ) < toLex (f ∘ ⇑(τ * Equiv.swap i j)) :=
    ⟨i, fun r hr ↦ by simp [Equiv.swap_apply_of_ne_of_ne hr.ne (hr.trans hij.lt).ne],
      by simpa using hlt⟩
  exact (τ_max _ (h_swap τ i j hij hlt hτ)).not_gt larger

open _root_.Finsupp _root_.LieModule _root_.LieSubalgebra _root_.Module _root_.Submodule _root_.LinearMap

variable {k W : Type*} {ι : Sort*} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W]
  (φ : ι → End k W) {S : Submodule k W} [Module.Finite k S]

/-- Let the endomorphisms `φ m` preserve the finite-dimensional subspace `S` and commute on it,
over an algebraically closed field, and let `U : Submodule k S` be proper. Then there are scalars
`χ m` whose joint generalised eigenspace in `S` is not contained in `U` and which are the
eigenvalues of a common non-zero eigenvector in `S`. -/
lemma New.exists_eigenvector_of_commute (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U : Submodule k S} (hU_ne : U ≠ ⊤) :
    ∃ χ : ι → k,
      -- (a) the joint generalised eigenspace of `χ` in `S` is not contained in `U`
      ¬(⨅ m : ι, End.maxGenEigenspace (restrict (φ m) (hS m)) (χ m) ≤ U) ∧
      -- (b) there is a common eigenvector with eigenvalues `χ`
      ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = χ m • x := by
  -- The restrictions of the `φ m` to `S` span an abelian Lie algebra `L` of endomorphisms, and `S`
  -- is the sum of its generalised weight spaces. One of them is not in `U`; take its weight.
  let : LieRing (End k S) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (End k S) := lieSpan k _ (Set.range fun m ↦ (φ m).restrict (hS m))
  -- `L` is abelian because its generators commute.
  have : IsLieAbelian L := isLieAbelian_lieSpan_iff.2 <| by
    rintro - ⟨m, rfl⟩ - ⟨n, rfl⟩
    exact sub_eq_zero.2 (LinearMap.ext fun x ↦ Subtype.ext (h_comm m n x x.property))
  obtain ⟨χ, hχ⟩ :
      ∃ χ : Weight k L S, ¬⨅ a : L, (genWeightSpaceOf S (χ a) a : Submodule k S) ≤ U := by
    by_contra! h_le
    refine hU_ne (eq_top_iff.2 ?_)
    rw [← LieSubmodule.top_toSubmodule (R := k) (L := L) (M := S),
      ← iSup_genWeightSpace_eq_top' k L S, LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun χ ↦ by simpa [genWeightSpace] using h_le χ
  -- A weight of `L` has a weight vector `x`; evaluate the weight on the generators `f m` of `L`.
  let f (m : ι) : L := ⟨(φ m).restrict (hS m), subset_lieSpan ⟨m, rfl⟩⟩
  obtain ⟨x, hx, h_eigen⟩ := exists_forall_lie_eq_smul k L S χ
  refine ⟨fun m ↦ χ (f m), ?_, x, x.2, by simpa using hx, fun m ↦ ?_⟩
  · -- The generalised eigenspace of `f m` for `χ (f m)` is its generalised weight space.
    exact fun h_le ↦ hχ ((le_iInf_comp _ f).trans h_le)
  · -- The bracket of `f m` with `x` is the value of `φ m` at `x`.
    exact congrArg Subtype.val (h_eigen (f m))

/-- Let the `φ m` preserve the finite-dimensional subspace `S` and commute on it, over an
algebraically closed field. If a linear form `l`, non-zero on `S`, satisfies `l ∘ φ m = η m • l`,
then `S` contains a non-zero common eigenvector with eigenvalues `η m`. -/
lemma New.exists_eigenvector_of_functional (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {η : ι → k} (l : W →ₗ[k] k)
    (hl_ne : ¬S ≤ l.ker) (hl : ∀ (m : ι) (x : W), l (φ m x) = η m * l x) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = η m • x := by
  -- Take a joint generalised eigenspace, of a character `χ`, on which `l` does not vanish.
  have ker_ne : l.ker.comap S.subtype ≠ ⊤ := by simpa using hl_ne
  obtain ⟨χ, not_le, eigenvector⟩ :
      ∃ χ : ι → k,
        ¬⨅ m, End.maxGenEigenspace (restrict (φ m) (hS m)) (χ m) ≤ l.ker.comap S.subtype ∧
        ∃ x ∈ S, x ≠ 0 ∧ ∀ m, φ m x = χ m • x :=
    exists_eigenvector_of_commute φ hS h_comm ker_ne
  suffices η_eq : η = χ by rwa [η_eq]
  refine funext fun m ↦ by_contra fun h_ne ↦ ?_
  -- As `l (ψ x) = (η m - χ m) * l x` for `ψ = φ m - χ m`, the form `l` kills every `ker (ψ ^ n)`.
  let ψ : End k S := restrict (φ m) (hS m) - χ m • 1
  have kills (n : ℕ) : ∀ x : S, (ψ ^ n) x = 0 → l x = 0 := by
    induction n with
    | zero => simp +contextual
    | succ n ih =>
      intro x hx
      have h_zero : l (ψ x) = 0 := ih (ψ x) (by simpa [pow_succ] using hx)
      simpa [ψ, sub_eq_zero, hl, h_ne] using h_zero
  refine not_le (iInf_le_of_le m fun x hx ↦ ?_)
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  exact kills n x hn

/-- Let Φ map words (lists of letters s) to endomorphisms of a finite-dimensional space over an
algebraically closed field, with Φ[s]Φ(L) = Φ(Ls). Suppose that the Φ[s] commute and have no
non-zero joint eigenvector with eigenvalues η_s. Then some finitely supported family of scalars
(c_L) has ∑ c_L ∏_{s∈L} η_s = 1 and ∑ c_L Φ(L) = 0. -/
lemma New.Variety.exists_words_comb_eq_zero [Module.Finite k W] {α : Type*}
    (Φ : List α → End k W) (mul_word : ∀ (s : α) (L : List α), Φ [s] * Φ L = Φ (L ++ [s]))
    (h_comm : ∀ s t : α, Commute (Φ [s]) (Φ [t])) {η : α → k}
    (no_eigen : ∀ x : W, (∀ s : α, Φ [s] x = η s • x) → x = 0) :
    ∃ f : List α →₀ k,
      f.sum (fun (L : List α) (a : k) ↦ a * (L.map η).prod) = 1 ∧
      f.sum (fun (L : List α) (a : k) ↦ a • Φ L) = 0 := by
  -- In the algebra `k × End k W` the pairs `(η s, Φ [s])` act by commuting multiplications on the
  -- span `S` of the pairs `w L` of all words, and the first coordinate is an eigenform for `η`.
  let w (L : List α) : k × End k W := ((L.map η).prod, Φ L)
  let S : Submodule k (k × End k W) := span k (Set.range w)
  let φ (s : α) : End k (k × End k W) := mulLeft k (η s, Φ [s])
  have stable (s : α) : ∀ y ∈ S, φ s y ∈ S :=
    mapsTo_span (Set.forall_mem_range.2 fun L ↦ ⟨L ++ [s], by simp [w, φ, mul_word, mul_comm]⟩)
  have comm (s t : α) : ∀ y ∈ S, φ s (φ t y) = φ t (φ s y) := by
    simp [φ, (h_comm _ _).left_comm, mul_left_comm]
  have not_le : ¬S ≤ (LinearMap.fst k k (End k W)).ker :=
    fun h_le ↦ one_ne_zero (h_le (subset_span ⟨[], rfl⟩))
  obtain ⟨⟨z, x⟩, mem, ne, eigen⟩ : ∃ y ∈ S, y ≠ 0 ∧ ∀ s : α, φ s y = η s • y :=
    exists_eigenvector_of_functional φ stable comm _ not_le fun _ _ ↦ rfl
  -- The values of `x` are joint eigenvectors for `η`, so `x = 0`; then `z ≠ 0` and `(1, 0) ∈ S`.
  have x_eigen (v : W) (s : α) : Φ [s] (x v) = η s • x v :=
    LinearMap.congr_fun (congrArg Prod.snd (eigen s)) v
  obtain rfl : x = 0 := LinearMap.ext fun v ↦ no_eigen _ (x_eigen v)
  have z_ne : z ≠ 0 := by simpa using ne
  have one_mem : (1, 0) ∈ S := by simpa [z_ne] using smul_mem S z⁻¹ mem
  -- So some combination of the `w L` is `(1, 0)`; read it off in the two coordinates.
  simpa [S, w, mem_span_range_iff_exists_finsupp, sum, ← prod_mk_sum] using one_mem

/-- A representation `ρ` of a commutative monoid over an algebraically closed field has a common
eigenvector in every non-zero finite-dimensional invariant subspace `S`, and its eigenvalues form
a character. -/
lemma New.exists_eigencharacter_of_ne_bot {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : S ≠ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x := by
  have comm (m n : M) : ∀ x ∈ S, ρ m (ρ n x) = ρ n (ρ m x) := by
    simp [← End.mul_apply, ← map_mul, mul_comm]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS_ne
  obtain ⟨χ, -, x, x_mem, x_ne, eigen⟩ := exists_eigenvector_of_commute ρ hS comm bot_ne_top
  -- The eigenvalues are multiplicative, since scalars are determined by their action on `x ≠ 0`.
  have χ_mul (m n : M) : χ (m * n) = χ m * χ n := by
    simpa [smul_left_inj, x_ne, eigen, smul_smul, mul_comm, eq_comm] using eigen (m * n)
  exact ⟨{ toFun := χ, map_one' := (smul_left_inj x_ne).1 (by simp [← eigen]), map_mul' := χ_mul },
    x, x_mem, x_ne, eigen⟩

/-- The form of `New.exists_eigencharacter_of_ne_bot` for a subspace `S` that is not contained in
the zero subspace. -/
lemma New.exists_eigencharacter {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : ¬S ≤ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x :=
  exists_eigencharacter_of_ne_bot ρ hS (mt le_of_eq hS_ne)

end CommonEigenvectors

/-! ## Eigensystems from a twisted trace identity -/

section EigensystemTransfer
open _root_.Module _root_.Module.End _root_.LinearMap _root_.Submodule

namespace New

variable {V V' I I' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- If `p ≠ ⊥` is finite dimensional, stable under `b` and contained in the generalised eigenspace
of `b` for `c ≠ 0`, then `b` has non-zero trace on `p`. -/
lemma trace_restrict_ne_zero {p : Submodule ℂ V} [FiniteDimensional ℂ p] {b : End ℂ V} {c : ℂ}
    (hc : c ≠ 0) (hp_ne : p ≠ ⊥) (hp_le : p ≤ maxGenEigenspace b c)
    (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace ℂ p (restrict b h_stable) ≠ 0 := by
  -- `b - c` is nilpotent on `p`, so it has trace zero: the trace of `b` is `c * finrank ℂ p`.
  have h_nil : IsNilpotent (restrict b h_stable - c • 1) :=
    isNilpotent_iff_of_finite.2 fun v ↦ mem_genEigenspace_top.1
      ((genEigenspace_restrict b p ⊤ c h_stable).ge (hp_le v.2))
  have h_trace : trace ℂ p (restrict b h_stable) = c * finrank ℂ p := by
    simpa [sub_eq_zero] using isNilpotent_trace_of_isNilpotent h_nil
  simp [h_trace, hc, hp_ne]

/-- Generalised eigenspaces for different eigenvalues meet trivially: in a complex vector space
`V`, a vector killed by a power of `f - μ` that lies in the generalised eigenspace of `f` for
`ν ≠ μ` is zero. -/
lemma eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace {f : End ℂ V} {μ ν : ℂ} (hne : μ ≠ ν)
    {N : ℕ} {v : V} (hμ : ((f - μ • 1) ^ N) v = 0) (hν : v ∈ maxGenEigenspace f ν) : v = 0 :=
  disjoint_def.1 (disjoint_genEigenspace f hne ⊤ ⊤) v ((mem_maxGenEigenspace f μ v).2 ⟨N, hμ⟩) hν

/-- If `s` intertwines `f` and `g`, that is `s * f = g * s`, and `u` commutes with `g`, then
`f * (u * s)` and `g * (u * s)` have the same trace. -/
lemma trace_mul_mul_eq_of_mul_eq_mul {f g s u : End ℂ V} (hs : s * f = g * s) (hu : Commute u g) :
    trace ℂ V (f * (u * s)) = trace ℂ V (g * (u * s)) := by
  rw [trace_mul_comm, mul_assoc, hs, ← mul_assoc, hu.eq, mul_assoc]

/-- Let `G a` be commuting elements of a complex algebra `R`, and let `S` be a finite-dimensional
subspace of `R` that is stable under left multiplication by the `G a`. If `τ` is a non-zero linear
form on `S`, then `τ z ≠ 0` for some joint generalised eigenvector `z ∈ S` of these
multiplications. -/
lemma exists_pow_sub_smul_mul_eq_zero_of_commute {R : Type*} {κ : Sort*} [Ring R] [Algebra ℂ R]
    {S : Submodule ℂ R} [FiniteDimensional ℂ S] {G : κ → R}
    (hG_comm : ∀ a a' : κ, Commute (G a) (G a')) (hG_maps : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S)
    {τ : S →ₗ[ℂ] ℂ} (hτ : τ.ker ≠ ⊤) :
    ∃ (χ : κ → ℂ) (z : S), τ z ≠ 0 ∧ ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : R) = 0 := by
  let L (a : κ) : End ℂ R := Algebra.lmul ℂ R (G a)
  have hL_comm (a a' : κ) : ∀ z ∈ S, L a (L a' z) = L a' (L a z) :=
    fun z _ ↦ (hG_comm a a').left_comm z
  -- Some joint generalised eigenspace of the left multiplications is not in the kernel of `τ`.
  obtain ⟨χ, h_not_le⟩ : ∃ χ : κ → ℂ,
      ¬⨅ a : κ, maxGenEigenspace ((L a).restrict (hG_maps a)) (χ a) ≤ τ.ker :=
    (exists_eigenvector_of_commute L hG_maps hL_comm hτ).imp fun _ hχ ↦ hχ.left
  obtain ⟨z, hz, hτ_ne⟩ :
      ∃ z ∈ ⨅ a : κ, maxGenEigenspace ((L a).restrict (hG_maps a)) (χ a), τ z ≠ 0 :=
    SetLike.not_le_iff_exists.1 h_not_le
  refine ⟨χ, z, hτ_ne, fun a ↦ ?_⟩
  have h_mem : (z : R) ∈ maxGenEigenspace (L a) (χ a) :=
    (genEigenspace_restrict (L a) S ⊤ (χ a) (hG_maps a)).le ((mem_iInf _).1 hz a)
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace (L a) (χ a) z).1 h_mem
  refine ⟨N, ?_⟩
  -- The power of `L a - χ a` is multiplication by the power of `G a - χ a`.
  rwa [show L a = Algebra.lmul ℂ R (G a) from rfl, ← map_one (Algebra.lmul ℂ R), ← map_smul,
    ← map_sub, ← map_pow] at hN

/-- A commuting family `A'`, indexed by `I'`, of operators on a finite-dimensional complex space
`V'` has a common eigenvector in the range of any non-zero operator `f` that commutes with it. -/
lemma exists_eigenvector_mem_range_of_commute [FiniteDimensional ℂ V'] {A' : I' → End ℂ V'}
    (hA' : ∀ a b : I', Commute (A' a) (A' b)) {f : End ℂ V'} (hf : ∀ a : I', Commute f (A' a))
    (hf_ne : f ≠ 0) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ ∀ a : I', A' a (f v) = Θ a • f v := by
  have : Nontrivial f.range := nontrivial_iff_ne_bot.2 (mt range_eq_bot.1 hf_ne)
  have h_stable (a : I') : ∀ u ∈ f.range, A' a u ∈ f.range :=
    Set.forall_mem_range.2 fun v ↦ ⟨A' a v, LinearMap.congr_fun (hf a).eq v⟩
  -- The `A' a` commute on the range of `f`, so they have a common eigenvector in it.
  obtain ⟨Θ, -, _, ⟨v, rfl⟩, hv, hΘ⟩ := exists_eigenvector_of_commute A' h_stable
    (fun a b u _ ↦ LinearMap.congr_fun (hA' a b).eq u) (U := ⊥) bot_ne_top
  exact ⟨Θ, v, hv, hΘ⟩

/-- An operator `g` that commutes with every `f a` preserves the joint generalised eigenspace of
the `f a` for any system of eigenvalues `θ`. -/
lemma apply_mem_iInf_maxGenEigenspace_of_commute {f : I → End ℂ V} {g : End ℂ V}
    (hg : ∀ a : I, Commute g (f a)) (θ : I → ℂ) (v : V)
    (hv : v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a) :=
  (mem_iInf _).2 fun a ↦ mapsTo_maxGenEigenspace_of_comm (hg a).symm (θ a) ((mem_iInf _).1 hv a)

/-- Let the operators `f a` and `g` on `V` preserve a subspace `p`. If the restriction of `g` to `p`
commutes with those of the `f a`, then `g` preserves the part in `p` of the joint generalised
eigenspace of the `f a` for any system of eigenvalues `θ`. -/
lemma apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict {p : Submodule ℂ V}
    {f : I → End ℂ V} {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p)
    (hg_maps : ∀ v ∈ p, g v ∈ p)
    (h_comm : ∀ a : I, Commute (g.restrict hg_maps) ((f a).restrict (hf_maps a))) (θ : I → ℂ)
    (v : V) (hv : v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by
  -- The space is the image in `V` of the joint generalised eigenspace of the restrictions.
  rw [inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨g.restrict hg_maps u, apply_mem_iInf_maxGenEigenspace_of_commute h_comm θ u hu, rfl⟩

/-- Let the operators `f a` and `g` on `V` preserve a subspace `p`. Suppose that `g` preserves the
part in `p` of the joint generalised `θ`-eigenspace of the `f a` and has non-zero trace on it. Then
the restriction of `g` to `p` has non-zero trace on the joint generalised `θ`-eigenspace of the
restrictions of the `f a`. The hypothesis `h_stable_restrict` serves to state the conclusion; it is
equivalent to `h_stable`. -/
lemma trace_restrict_iInf_maxGenEigenspace_ne_zero {p : Submodule ℂ V} {f : I → End ℂ V}
    {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p) (hg_maps : ∀ v ∈ p, g v ∈ p) (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a),
      g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) (g.restrict h_stable) ≠ 0)
    (h_stable_restrict : ∀ v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a),
      g.restrict hg_maps v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)) :
    trace ℂ ↥(⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a))
      ((g.restrict hg_maps).restrict h_stable_restrict) ≠ 0 := by
  -- The eigenspace in `V` is the image of `U`, on which `g` is conjugate to its restriction.
  let U : Submodule ℂ p := ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)
  have h_image : p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) = U.map p.subtype :=
    inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps
  let e : ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) ≃ₗ[ℂ] U :=
    (LinearEquiv.ofEq _ _ h_image).trans (p.equivSubtypeMap U).symm
  have h_conj : e.conj (g.restrict h_stable) = (g.restrict hg_maps).restrict h_stable_restrict :=
    rfl
  rwa [← h_conj, trace_conj']

/-- For families `A` and `A'` of operators on spaces `W` and `W'`, the pairs `(x, y)` such that
`x` commutes with `A`, `y` with `A'`, and `tr (y * t.2 * s) = c * tr (x * t.1)` for all `t` in `Q`
whose second component commutes with `A'`. -/
def traceIdentityMultipliers {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (A : J → End ℂ W) (A' : J' → End ℂ W') (s : End ℂ W') (c : ℂ)
    (Q : Set (End ℂ W × End ℂ W')) : Submodule ℂ (End ℂ W × End ℂ W') where
  carrier := {z : End ℂ W × End ℂ W' |
    (∀ a : J, Commute z.1 (A a)) ∧ (∀ a : J', Commute z.2 (A' a)) ∧
    ∀ t ∈ Q, (∀ a : J', Commute t.2 (A' a)) →
      trace ℂ W' (z.2 * t.2 * s) = c * trace ℂ W (z.1 * t.1)}
  zero_mem' := by simp
  add_mem' := fun ⟨hx, hy, htr⟩ ⟨hx', hy', htr'⟩ ↦
    ⟨fun a ↦ (hx a).add_left (hx' a), fun a ↦ (hy a).add_left (hy' a), fun t ht ht_comm ↦ by
      simp [add_mul, mul_add, htr t ht ht_comm, htr' t ht ht_comm]⟩
  smul_mem' := fun r _ ⟨hx, hy, htr⟩ ↦
    ⟨fun a ↦ (hx a).smul_left r, fun a ↦ (hy a).smul_left r, fun t ht ht_comm ↦ by
      simp [htr t ht ht_comm, mul_left_comm]⟩

section Multipliers

variable {W W' : Type*} {J J' : Sort*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {A : J → End ℂ W} {A' : J' → End ℂ W'} {s : End ℂ W'} {c : ℂ} {Q : Set (End ℂ W × End ℂ W')}

/-- The multipliers of a trace identity are stable under left multiplication by a pair
`(A a, A' a')` that maps `Q` into itself, if each of the families `A`, `A'` commutes. -/
lemma mk_mul_mem_traceIdentityMultipliers (hA : ∀ a b : J, Commute (A a) (A b))
    (hA' : ∀ a b : J', Commute (A' a) (A' b)) {a : J} {a' : J'}
    (hQ : ∀ t ∈ Q, (A a, A' a') * t ∈ Q) {z : End ℂ W × End ℂ W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    (A a, A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by
  obtain ⟨hx, hy, htr⟩ := hz
  refine ⟨fun b ↦ (hA a b).mul_left (hx b), fun b ↦ (hA' a' b).mul_left (hy b),
    fun t ht ht_comm ↦ ?_⟩
  have h_shift : trace ℂ W' (z.2 * (A' a' * t.2) * s) = c * trace ℂ W (z.1 * (A a * t.1)) :=
    htr _ (hQ t ht) fun b ↦ (hA' a' b).mul_left (ht_comm b)
  change trace ℂ W' (A' a' * z.2 * t.2 * s) = c * trace ℂ W (A a * z.1 * t.1)
  rwa [← mul_assoc z.2, ← mul_assoc z.1, (hx a).eq, (hy a').eq] at h_shift

/-- If `s * A' a = A' a' * s` in a commuting family `A'`, the multipliers of a trace identity are
stable under left multiplication by `(0, A' a - A' a')`. -/
lemma zero_sub_mul_mem_traceIdentityMultipliers (hA' : ∀ a b : J', Commute (A' a) (A' b))
    {a a' : J'} (h_twist : s * A' a = A' a' * s) {z : End ℂ W × End ℂ W'}
    (hz : z ∈ traceIdentityMultipliers A A' s c Q) :
    ((0 : End ℂ W), A' a - A' a') * z ∈ traceIdentityMultipliers A A' s c Q := by
  obtain ⟨-, hy, -⟩ := hz
  refine ⟨by simp, fun b ↦ ((hA' a b).sub_left (hA' a' b)).mul_left (hy b),
    fun t _ ht_comm ↦ ?_⟩
  have h_cycle : trace ℂ W' (A' a * (z.2 * t.2 * s)) = trace ℂ W' (A' a' * (z.2 * t.2 * s)) :=
    trace_mul_mul_eq_of_mul_eq_mul h_twist ((hy a').mul_left (ht_comm a'))
  change trace ℂ W' ((A' a - A' a') * z.2 * t.2 * s) = c * trace ℂ W (0 * z.1 * t.1)
  simpa [sub_mul, mul_assoc, sub_eq_zero] using h_cycle

end Multipliers

/-- Let `G a` be operators on a finite-dimensional complex space `V'`. Suppose that the image of a
non-zero operator `f`, commuting with a commuting family `A'` indexed by a type `I'`, lies in the
generalised `χ a`-eigenspace of each `G a`. Then `A'` has a common eigenvector in that image, and
the only eigenvalue that `G a` can have at it is `χ a`. -/
lemma exists_eigenvector_and_forall_eigenvalue_eq [FiniteDimensional ℂ V'] {κ : Sort*}
    {A' : I' → End ℂ V'} (hA' : ∀ a a' : I', Commute (A' a) (A' a')) {f : End ℂ V'}
    (hf : ∀ a : I', Commute f (A' a)) (hf_ne : f ≠ 0) {G : κ → End ℂ V'} {χ : κ → ℂ}
    (h_range : ∀ (a : κ) (v : V'), f v ∈ maxGenEigenspace (G a) (χ a)) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ (∀ a : I', A' a (f v) = Θ a • f v) ∧
      ∀ (a : κ) (z : ℂ), G a (f v) = z • f v → χ a = z := by
  obtain ⟨Θ, v, hv, hΘ⟩ := exists_eigenvector_mem_range_of_commute hA' hf hf_ne
  refine ⟨Θ, v, hv, hΘ, fun a z hz ↦ by_contra fun h_ne ↦ ?_⟩
  exact hv (disjoint_def.1 (disjoint_genEigenspace (G a) h_ne ⊤ ⊤) _ (h_range a v)
    (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 hz)))

/-- Let `A` and `A'` be commuting families of operators on finite-dimensional complex spaces `V`
and `V'`, and let `s` be an operator on `V'`. Suppose that `A b` has non-zero trace on the joint
generalised `θ`-eigenspace of the `A (k a)`. Let `Q` be a set of pairs of operators that contains
`(A b, A' i)` and is stable under left multiplication by the `(A (k a), A' (j a))`. Suppose that
`tr (t.2 * s) = c * tr t.1` for all `t` in `Q`, where `c ≠ 0`. Then `A'` has a common eigenvector in
the image of `A' i` whose system of eigenvalues `Θ` satisfies `Θ ∘ j = θ`, and `Θ a = Θ a'` whenever
`s * A' a = A' a' * s`. The hypothesis `h_stable` serves to state the trace hypothesis; it follows
from `hA` by `New.apply_mem_iInf_maxGenEigenspace_of_commute`. -/
lemma exists_eigenvector_of_trace_mul_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {J : Sort*} {A : J → End ℂ V} {A' : I' → End ℂ V'} (hA : ∀ a a' : J, Commute (A a) (A a'))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a),
      A b v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(⨅ a : I, maxGenEigenspace (A (k a)) (θ a)) ((A b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ V × End ℂ V')} (hQ_mem : (A b, A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ V t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, (A (k a), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  -- The multipliers `(x, y)` of the trace identity form a space `S` on which commuting pairs `G a`
  -- act. A joint generalised eigenvector `(x, y)` with `tr (x * A b | U) ≠ 0` has `y * A' i ≠ 0`,
  -- and a common eigenvector of `A'` in the range of `y * A' i` has the required eigenvalues.
  -- `U` is the generalised `θ`-eigenspace of `A ∘ k`.
  let U : Submodule ℂ V := ⨅ a : I, maxGenEigenspace (A (k a)) (θ a)
  have hU {g : End ℂ V} (hg : ∀ a : J, Commute g (A a)) (v : V) (hv : v ∈ U) : (g * A b) v ∈ U :=
    apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ (hg (k a)).mul_left (hA b (k a))) θ v hv
  let S : Submodule ℂ (End ℂ V × End ℂ V') := traceIdentityMultipliers A A' s c Q
  -- The commuting pairs: `(A (k a), A' (j a))`, and `(0, A' a - A' a')` if `s` intertwines the two.
  let κ : Type _ := I ⊕ {e : I' × I' // s * A' e.1 = A' e.2 * s}
  let G : κ → End ℂ V × End ℂ V' :=
    Sum.elim (fun a ↦ (A (k a), A' (j a))) fun ⟨(a, a'), _⟩ ↦ (0, A' a - A' a')
  have hG_comm : ∀ a a' : κ, Commute (G a) (G a') := by simp [κ, G, hA, hA', Prod.commute_iff]
  have hGS : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S := by
    rintro (a | ⟨⟨a, a'⟩, h_twist⟩) z hz
    · exact mk_mul_mem_traceIdentityMultipliers hA hA' (fun t ht ↦ hQ_stable t ht a) hz
    · exact zero_sub_mul_mem_traceIdentityMultipliers hA' h_twist hz
  -- The form `τ (x, y) = tr (x * A b | U)` on `S` is not zero at `1`, by `h_trace_ne`.
  let ρ : S →ₗ[ℂ] End ℂ U :=
    { toFun := fun z ↦ ((z : End ℂ V × End ℂ V').1 * A b).restrict (hU z.property.left)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let τ : S →ₗ[ℂ] ℂ := trace ℂ U ∘ₗ ρ
  have one_mem : (1 : End ℂ V × End ℂ V') ∈ S :=
    ⟨fun _ ↦ .one_left _, fun _ ↦ .one_left _, fun t ht _ ↦ by simpa using hQ_trace t ht⟩
  have h_one : τ ⟨1, one_mem⟩ = trace ℂ U ((A b).restrict h_stable) := rfl
  have hτ : τ.ker ≠ ⊤ := fun h_top ↦
    h_trace_ne (h_one.symm.trans (LinearMap.congr_fun (ker_eq_top.1 h_top) ⟨1, one_mem⟩))
  -- A generalised eigenvector `(x, y) ∈ S` of multiplication by the `G a` with `τ (x, y) ≠ 0`.
  obtain ⟨χ, ⟨⟨x, y⟩, hx, hy, htr⟩, hτ_ne, h_nil⟩ : ∃ (χ : κ → ℂ) (z : S), τ z ≠ 0 ∧
      ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : End ℂ V × End ℂ V') = 0 :=
    exists_pow_sub_smul_mul_eq_zero_of_commute hG_comm hGS hτ
  choose N hN using h_nil
  have hN_fst (a : κ) (v : V) : (((G a).1 - χ a • 1) ^ N a) (x v) = 0 :=
    LinearMap.congr_fun (congrArg Prod.fst (hN a)) v
  have hN_snd (a : κ) (v : V') : (((G a).2 - χ a • 1) ^ N a) (y v) = 0 :=
    LinearMap.congr_fun (congrArg Prod.snd (hN a)) v
  -- The range of `x` is in the generalised `χ a`-eigenspace of `(G a).1`, and `x * A b` is a
  -- non-zero map of `U` to itself: so `χ` is `θ` on the first pairs and `0` on the others.
  have h_eig (v : U) (a : κ) : (x * A b) v ∈ maxGenEigenspace (G a).1 (Sum.elim θ 0 a) := by
    rcases a with a | e
    · exact (mem_iInf _).1 (hU hx v v.2) a
    · exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (by simp [G]))
  have hχ (a : κ) : χ a = Sum.elim θ 0 a := by
    by_contra h_ne
    have hzero (v : U) : (x * A b) v = 0 :=
      eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace h_ne (hN_fst a (A b v)) (h_eig v a)
    have hρ : ρ ⟨(x, y), hx, hy, htr⟩ = 0 := ext fun v ↦ Subtype.ext (hzero v)
    exact hτ_ne (by simp [τ, hρ])
  obtain rfl : χ = Sum.elim θ 0 := funext hχ
  -- If `y * A' i = 0`, the identity at `(A b, A' i)` gives `tr (x * A b) = 0`; but `x * A b` has
  -- range in `U`, so this trace is `τ (x, y)`.
  have h_ne : y * A' i ≠ 0 := by
    intro hzero
    have h_identity : trace ℂ V' (y * A' i * s) = c * trace ℂ V (x * A b) := htr _ hQ_mem (hA' i)
    have htrace : trace ℂ V (x * A b) = 0 := by simpa [hzero, hc] using h_identity
    have h_range (v : V) : (x * A b) v ∈ U :=
      (mem_iInf _).2 fun a ↦
        (mem_maxGenEigenspace (A (k a)) (θ a) _).2 ⟨N (.inl a), hN_fst (.inl a) (A b v)⟩
    exact hτ_ne ((trace_restrict_eq_of_forall_mem U (x * A b) h_range).trans htrace)
  -- A common eigenvector of the `A' a` in the range of `y * A' i`. It lies in the range of `y`, so
  -- an eigenvalue of `(G a).2` on it is `Sum.elim θ 0 a`.
  obtain ⟨Θ, v, hv, hΘ, eigval_eq⟩ : ∃ (Θ : I' → ℂ) (v : V'),
      (y * A' i) v ≠ 0 ∧ (∀ a : I', A' a ((y * A' i) v) = Θ a • (y * A' i) v) ∧
      ∀ (a : κ) (z : ℂ), (G a).2 ((y * A' i) v) = z • (y * A' i) v → Sum.elim θ 0 a = z :=
    exists_eigenvector_and_forall_eigenvalue_eq hA' (fun a ↦ (hy a).mul_left (hA' i a)) h_ne
      fun a v ↦ (mem_maxGenEigenspace _ _ _).2 ⟨N a, hN_snd a (A' i v)⟩
  have h_invariant (a a' : I') (h_twist : s * A' a = A' a' * s) : Θ a = Θ a' := by
    have h_sub : (A' a - A' a') ((y * A' i) v) = (Θ a - Θ a') • (y * A' i) v := by
      rw [LinearMap.sub_apply, hΘ, hΘ, sub_smul]
    exact sub_eq_zero.1 (eigval_eq (.inr ⟨(a, a'), h_twist⟩) _ h_sub).symm
  have h_extends : Θ ∘ j = θ := funext fun a ↦ (eigval_eq (.inl a) (Θ (j a)) (hΘ (j a))).symm
  exact ⟨Θ, (y * A' i) v, y v, h_invariant, h_extends, LinearMap.congr_fun (hy i).eq v, hv, hΘ⟩

/-- The form of `New.exists_eigenvector_of_trace_mul_eq` for operators `B a` on a complex vector
space `V` that preserve a finite-dimensional subspace `p` and commute on it. Let `A'` be a commuting
family on a finite-dimensional space `V'` and `s` an operator on `V'`. Suppose that `B b` has
non-zero trace on the part in `p` of the joint generalised `θ`-eigenspace of the `B (k a)`. Let `Q`
be a set of pairs of operators on `p` and `V'` that contains `(B b | p, A' i)` and is stable under
left multiplication by the `(B (k a) | p, A' (j a))`. Suppose that `tr (t.2 * s) = c * tr t.1` for
all `t` in `Q`, where `c ≠ 0`. Then `A'` has a common eigenvector in the image of `A' i` whose
system of eigenvalues `Θ` satisfies `Θ ∘ j = θ`, and `Θ a = Θ a'` whenever `s * A' a = A' a' * s`.
The hypothesis `h_stable` serves to state the trace hypothesis; it follows from `hB_comm` by
`New.apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict`. -/
lemma exists_eigenvector_of_trace_identity {p : Submodule ℂ V} [FiniteDimensional ℂ p]
    [FiniteDimensional ℂ V'] {J : Sort*} {B : J → End ℂ V} {A' : I' → End ℂ V'}
    (hB_maps : ∀ a : J, ∀ v ∈ p, B a v ∈ p)
    (hB_comm : ∀ a a' : J, Commute ((B a).restrict (hB_maps a)) ((B a').restrict (hB_maps a')))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a),
      B b v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a)) ((B b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ p × End ℂ V')}
    (hQ_mem : ((B b).restrict (hB_maps b), A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ p t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, ((B (k a)).restrict (hB_maps (k a)), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  -- Pass to the restrictions `A a` to `p` and their joint generalised `θ`-eigenspace `U`.
  let A (a : J) : End ℂ p := (B a).restrict (hB_maps a)
  let U : Submodule ℂ p := ⨅ a : I, maxGenEigenspace (A (k a)) (θ a)
  have hU_stable : ∀ v ∈ U, A b v ∈ U :=
    apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hB_comm b (k a)) θ
  exact exists_eigenvector_of_trace_mul_eq (A := A) hB_comm hA' k j b i θ hU_stable
    (trace_restrict_iInf_maxGenEigenspace_ne_zero (fun a ↦ hB_maps (k a)) (hB_maps b) θ h_stable
      h_trace_ne hU_stable) hc hQ_mem hQ_trace hQ_stable

end New

end EigensystemTransfer

/-!
## Amitsur's theorem on integral characteristic polynomials

Let ρ be a B-algebra map from a ring Λ to n × n matrices over a commutative B-algebra A. The
question is when the characteristic polynomials of the ρ(w) have coefficients in the image of B, the
range of `algebraMap B A`.
-/

namespace New

variable {B A n Λ : Type*} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A]
  [Ring Λ] [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A)

open _root_.Polynomial _root_.Submodule _root_.AdjoinRoot _root_.Matrix _root_.Finset _root_.Fintype _root_.Algebra _root_.Function

/-- Scaling a square matrix of size `card n` by `a` multiplies the `k`-th coefficient of its
characteristic polynomial by `a ^ (card n - k)`. -/
lemma charpoly_smul_coeff (a : A) (M : Matrix n n A) (k : ℕ) :
    (a • M).charpoly.coeff k = a ^ (Fintype.card n - k) * M.charpoly.coeff k := by
  nontriviality A
  by_cases! h : card n < k
  · simp [coeff_eq_zero_of_natDegree_lt, h]
  -- The coefficient is a signed sum of principal minors of size `card n - k`.
  obtain ⟨m, hm, rfl⟩ : ∃ m ≤ card n, k = card n - m := ⟨card n - k, by omega, by omega⟩
  have h_minor (s : Finset n) (hs : s ∈ univ.powersetCard m) :
      ((a • M).submatrix (Subtype.val : s → n) Subtype.val).det =
        a ^ m * (M.submatrix (Subtype.val : s → n) Subtype.val).det := by
    simp [submatrix_smul, (mem_powersetCard.1 hs).2]
  rw [charpoly_coeff_eq_sum_minors _ _ hm, charpoly_coeff_eq_sum_minors _ _ hm,
    sum_congr rfl h_minor, ← mul_sum, Nat.sub_sub_self hm, mul_left_comm]

end New

/-!
## Diagonalisation and Sylvester's law of inertia

Linear algebra over ℂ for square matrices indexed by a finite type n.
-/

section SylvesterInertia

open _root_.Matrix _root_.Equiv _root_.Int _root_.Finset _root_.Equiv.Finset _root_.ComplexOrder _root_.Module.End

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n] {g h : Matrix n n ℂ}

/-- If the characteristic polynomial of a complex square matrix g vanishes at pairwise distinct
numbers x_i, one for each row index i, then g is conjugate by an invertible matrix to the
diagonal matrix with entries x_i. -/
lemma isConj_diagonal_of_isRoot_charpoly {x : n ↪ ℂ} (hg : ∀ i : n, g.charpoly.IsRoot (x i)) :
    IsConj (diagonal x) g := by
  -- Each root is an eigenvalue. Eigenvectors for the distinct roots are independent; they are the
  -- columns of the conjugating matrix.
  have h_eig (i : n) : HasEigenvalue (toLin' g) (x i) := by
    simpa [hasEigenvalue_iff_isRoot_charpoly] using hg i
  choose v hv using fun i : n ↦ (h_eig i).exists_hasEigenvector
  have h_unit : IsUnit (of v)ᵀ :=
    linearIndependent_cols_iff_isUnit.1 (eigenvectors_linearIndependent' _ x x.injective v hv)
  have h_conj : (of v)ᵀ * diagonal x = g * (of v)ᵀ := by
    ext i j
    have h_col : (g *ᵥ v j) i = (x j • v j) i := congrFun (hv j).apply_eq_smul i
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm, diagonal_apply] using h_col.symm
  exact ⟨h_unit.unit, by rwa [SemiconjBy, h_unit.unit_spec]⟩

end New

end SylvesterInertia
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.TensorChains
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of linear maps, tensor products of their data, and separation by forms

The file composes initial segments of a chain of linear maps and computes the index of the
stabiliser of a nonzero vector in a finite general linear group. It extends a chain of bilinear
steps from pure data to arbitrary tensors of the data.

## Main definitions and results

* `New.index_stabilizer_GL_vector`: over a finite field `F`, the stabiliser in `GL n F` of a nonzero
  vector has index `|F| ^ |n| - 1`, by orbit-stabiliser.
* `New.TensorChain`: the tensor product `S (j-1) ⊗ (⋯ ⊗ (S 0 ⊗ ℂ))`, which is `ℂ` for `j = 0`.
* `New.TensorChain.lift`, `New.TensorChain.lift_pure`: for `x` in `M 0`, the linear map to `M j`
  that sends a pure tensor to the composite (`New.compUpTo`) of the maps `b i (f i)`, `i < j`,
  applied to `x`.
* `New.TensorChain.ofPairs`, `New.TensorChain.lift_ofPairs`: data of double steps regrouped into
  single factors.
* `New.tensor_eq_zero_of_separating`: over a principal ideal domain, if the forms `f i` on `U` have
  no common zero but `0` and `V` is torsion-free, then the maps `U ⊗ V → V`,
  `u ⊗ v ↦ f i u • v`, have no common zero but `0`.
-/

noncomputable section

/-!
## Composites of chains and the stabiliser of a vector in a finite GL

* `New.exists_GL_smul_single`: a vector with a unit entry is a column of an invertible matrix.
-/

section CompositionChain

variable {R n : Type _} [CommRing R] [Fintype n] [DecidableEq n]

/-- For linear maps `L i : M i → M (i + 1)`, the composite `L (j-1) ∘ ⋯ ∘ L 0 : M 0 → M j`; the
identity for `j = 0`. -/
def New.compUpTo {M : ℕ → Type _} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => LinearMap.id
  | j + 1 => L j ∘ₗ compUpTo L j

section

variable {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
  (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1))

lemma New.compUpTo_zero_apply (x : M 0) : compUpTo L 0 x = x :=
  rfl

lemma New.compUpTo_succ_apply (j : ℕ) (x : M 0) : compUpTo L (j + 1) x = L j (compUpTo L j x) :=
  rfl

end

open _root_.Matrix _root_.MulAction

/-- Over a commutative ring, a vector with a unit entry is, for any `i`, the `i`-th column
`g • Pi.single i 1` of an invertible matrix `g`. -/
lemma New.exists_GL_smul_single {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by
  -- Put `v` in the `j`-th column of the identity (determinant `v j`), then swap columns `i` and
  -- `j`.
  obtain ⟨j, hj⟩ := hv
  have h_det : IsUnit (updateCol 1 j v).det := by simpa [← cramer_apply] using hj
  exact ⟨.mk'' _ h_det * .swap R j i, funext fun _ ↦ by simp [Units.smul_def]⟩

/-- Over a finite field `F`, the stabiliser in `GL n F` of a nonzero vector has index
`|F| ^ |n| - 1`, the number of nonzero vectors. -/
lemma New.index_stabilizer_GL_vector {F : Type*} [Field F] [Finite F] {u : n → F} (hu : u ≠ 0) :
    (stabilizer (GL n F) u).index = Nat.card F ^ Fintype.card n - 1 := by
  -- By orbit-stabiliser the index is the size of the orbit, which is the set of nonzero vectors.
  -- Any index `j` will do (one exists as `u ≠ 0`): compute the orbit of the basis vector `e_j`.
  obtain ⟨j, -⟩ := Function.ne_iff.1 hu
  have h_mem_orbit (v : n → F) (hv : v ≠ 0) : v ∈ orbit (GL n F) (Pi.single j 1 : n → F) :=
    exists_GL_smul_single (by simpa [Function.ne_iff] using hv) j
  have h_orbit : orbit (GL n F) u = {0}ᶜ := by
    rw [orbit_eq_iff.2 (h_mem_orbit u hu)]
    -- An invertible matrix does not send `e_j` to `0`.
    exact subset_antisymm (by simp [mem_orbit_iff, smul_eq_zero_iff_eq]) h_mem_orbit
  rw [index_stabilizer, h_orbit, Set.ncard_compl]
  simp [Nat.card_fun]

end CompositionChain

/-!
## Iterated tensor products of data and the multilinear chain of maps

A chain of bilinear steps `b j : S j → M j → M (j + 1)` is multilinear in its data, so it factors
through the tensor product of the spaces `S j`, and so extends from pure data to arbitrary tensors.
-/

section TensorChain

open _root_.TensorProduct _root_.LinearMap _root_.Finset

variable (S : ℕ → Type)
  {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (S j)] [∀ j : ℕ, Module ℂ (S j)]
  [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module ℂ (M j)]
  (b : ∀ j : ℕ, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1)) (t : ∀ j : ℕ, S j →ₗ[ℂ] S j) (f : ∀ j : ℕ, S j)

/-- The complex tensor product `S (j-1) ⊗ (⋯ ⊗ (S 0 ⊗ ℂ))`, equal to `ℂ` for `j = 0`. Below it is
written `S (j-1) ⊗ ⋯ ⊗ S 0`, the last factor `ℂ` (and `1` in pure tensors) being left out. -/
def New.TensorChain : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ ℂ
  | j + 1 => ModuleCat.of ℂ (S j ⊗[ℂ] TensorChain j)

namespace New.TensorChain

variable {S}

/-- For a family of vectors `f i` in `S i`, the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0` in
`S (j-1) ⊗ ⋯ ⊗ S 0`; it is `1 : ℂ` for `j = 0`. -/
def pure (j : ℕ) : TensorChain S j :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) (f i)) j (1 : ℂ)

lemma pure_zero : pure f 0 = (1 : ℂ) :=
  rfl

lemma pure_succ (j : ℕ) : pure f (j + 1) = f j ⊗ₜ[ℂ] pure f j :=
  rfl

/-- Two steps at once: the linear map from `S (2 * i) ⊗ S (2 * i + 1)` to
`Hom (M (2 * i), M (2 * i + 2))` sending `s ⊗ s'` to `b (2 * i + 1) s' ∘ b (2 * i) s`. -/
def liftInPairs (i : ℕ) : S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] M (2 * i) →ₗ[ℂ] M (2 * (i + 1)) :=
  _root_.TensorProduct.lift ((llcomp ℂ (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂ (b (2 * i + 1))
    (b (2 * i))).flip

/-- For bilinear maps `b i : S i → M i → M (i + 1)` and `x` in `M 0`, the linear map from
`S (j-1) ⊗ ⋯ ⊗ S 0` to `M j` that sends `f (j-1) ⊗ ⋯ ⊗ f 0` to
`(b (j-1) (f (j-1)) ∘ ⋯ ∘ b 0 (f 0)) x`. -/
def lift (x : M 0) : ∀ j : ℕ, TensorChain S j →ₗ[ℂ] M j
  | 0 => toSpanSingleton ℂ (M 0) x
  | j + 1 => TensorProduct.lift ((b j).compl₂ (lift x j))

lemma lift_zero_apply (x : M 0) (c : ℂ) : lift b x 0 c = c • x :=
  rfl

/-- On `s ⊗ z`, the lift of length `j + 1` applies the step `b j s` to the lift of `z`. -/
lemma lift_succ_tmul (x : M 0) (j : ℕ) (s : S j) (z : TensorChain S j) :
    lift b x (j + 1) (s ⊗ₜ[ℂ] z) = b j s (lift b x j z) :=
  rfl

/-- On the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0`, the map `lift b x j` takes the value
`(b (j-1) (f (j-1)) ∘ ⋯ ∘ b 0 (f 0)) x`, the composite `compUpTo` of the steps applied to `x`. -/
@[simp] lemma lift_pure (x : M 0) (j : ℕ) :
    lift b x j (pure f j) = compUpTo (fun i : ℕ ↦ b i (f i)) j x := by
  induction j with
  | zero => rw [pure_zero, lift_zero_apply, one_smul, compUpTo_zero_apply]
  | succ j ih => rw [pure_succ, lift_succ_tmul, ih, compUpTo_succ_apply]

/-- The lift is additive in the starting vector: at `x - y` it is the difference of the lifts at `x`
and at `y`. -/
lemma lift_sub (x y : M 0) (m : ℕ) (s : TensorChain S m) :
    lift b (x - y) m s = lift b x m s - lift b y m s := by
  induction m with
  | zero => exact smul_sub (show ℂ from s) x y
  | succ m ih =>
    -- Both sides are linear in `s`, so it is enough to compare them on `u ⊗ r`.
    refine LinearMap.congr_fun (g := lift b x (m + 1) - lift b y (m + 1))
      (TensorProduct.ext' (M := S m) (N := TensorChain S m) fun u r ↦ ?_) s
    change b m u (lift b (x - y) m r) = b m u (lift b x m r) - b m u (lift b y m r)
    rw [ih r, map_sub]

/-- For endomorphisms `t i` of `S i`, the endomorphism `t (j-1) ⊗ ⋯ ⊗ t 0` of
`S (j-1) ⊗ ⋯ ⊗ S 0`; the identity of `ℂ` for `j = 0`. -/
def map : (j : ℕ) → TensorChain S j →ₗ[ℂ] TensorChain S j :=
  lift (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i) (1 : ℂ)

/-- The map `t (j-1) ⊗ ⋯ ⊗ t 0` sends the pure tensor `f (j-1) ⊗ ⋯ ⊗ f 0` to the pure tensor
with factors `t i (f i)`. -/
@[simp] lemma map_pure (j : ℕ) : map t j (pure f j) = pure (fun i : ℕ ↦ t i (f i)) j :=
  lift_pure (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i) f (1 : ℂ) j

/-- Scaling the factor `f j` by `c j` for each `j < m` scales the pure tensor
`f (m-1) ⊗ ⋯ ⊗ f 0` by the product of the `c j`. -/
lemma pure_smul {g : ∀ j : ℕ, S j} (c : ℕ → ℂ) (m : ℕ) (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    pure g m = (∏ j ∈ range m, c j) • pure f m := by
  induction m with
  | zero => rw [prod_range_zero, one_smul, pure_zero, pure_zero]
  | succ m ih =>
    simp only [pure_succ, hg m m.lt_succ_self, ih fun j hj ↦ hg j (hj.trans m.lt_succ_self),
      prod_range_succ_comm]
    exact smul_tmul_smul (c m) (∏ j ∈ range m, c j) (f m) (pure f m)

/-- The pure tensor `g (m-1) ⊗ ⋯ ⊗ g 0` depends only on the factors of index less than `m`. -/
@[congr] lemma pure_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    pure g m = pure h m := by
  simpa using pure_smul h (g := g) 1 m (by simpa using hgh)

/-- Multilinearity: the pure tensor of the finite sums `∑ a, g j a`, `j < n`, is the sum over the
tuples of indices `y` of the pure tensors of the terms `g j (y j)`. Here `F y` is any family with
`F y j = g j (y j)` for `j < n`. -/
lemma pure_sum {Y : ℕ → Type*} [∀ j : ℕ, Fintype (Y j)] (g : ∀ j : ℕ, Y j → S j) {n : ℕ}
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    pure (fun j : ℕ ↦ ∑ a : Y j, g j a) n = ∑ y : (∀ i : Fin n, Y i), pure (F y) n := by
  induction n with
  | zero => rw [Fintype.sum_unique, pure_zero, pure_zero]
  | succ n ih =>
    -- A tuple of length `n + 1` is a last index `a` and a tuple `z` of length `n`.
    let e : Y n × (∀ i : Fin n, Y i) ≃ ∀ i : Fin (n + 1), Y i := Fin.snocEquiv fun i ↦ Y i
    have h_last (a : Y n) (z : ∀ i : Fin n, Y i) : F (e (a, z)) n = g n a := by
      simpa [e, Fin.snocEquiv] using hF (e (a, z)) (Fin.last n)
    have h_init (a : Y n) :
        pure (fun j : ℕ ↦ ∑ a' : Y j, g j a') n = ∑ z : (∀ i : Fin n, Y i), pure (F (e (a, z))) n :=
      ih _ fun z i ↦ by simpa [e, Fin.snocEquiv] using hF (e (a, z)) i.castSucc
    rw [← e.sum_comp, Fintype.sum_prod_type, pure_succ, sum_tmul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h_init a, tmul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [pure_succ, h_last]

/-- The double step with datum `s ⊗ s'` is the step `b (2 * i) s` followed by
`b (2 * i + 1) s'`. -/
lemma liftInPairs_tmul (i : ℕ) (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ s') y = b (2 * i + 1) s' (b (2 * i) s y) :=
  rfl

/-- Let `b j : S j →ₗ M j →ₗ M (j + 1)` be bilinear steps and `f j : S j`. Composing the double
steps `liftInPairs b i (f (2 * i) ⊗ₜ f (2 * i + 1))` for `i < p` gives the same value at `x` as
composing the single steps `b j (f j)` for `j < 2 * p`. -/
lemma compUpTo_liftInPairs_tmul (p : ℕ) (x : M 0) :
    compUpTo (M := fun i : ℕ ↦ M (2 * i))
        (fun i : ℕ ↦ liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x =
      compUpTo (fun j : ℕ ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    -- The right side has `2 * (p + 1) = 2 * p + 1 + 1` steps.
    rw [compUpTo_succ_apply, ih, liftInPairs_tmul]
    rfl

/-- For data `τ i` in `S (2 * i) ⊗ S (2 * i + 1)` of `p` double steps, the tensor
`τ (p-1) ⊗ ⋯ ⊗ τ 0` regrouped into `2 * p` single factors. -/
def ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) : TensorChain S (2 * p) :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S (2 * i))
    (fun i : ℕ ↦ liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
      (fun j : ℕ ↦ TensorProduct.mk ℂ (S j) (TensorChain S j)) i (τ i)) p (1 : ℂ)

end New.TensorChain

end TensorChain

/-! ## Linear forms separating the points of a tensor product -/

section TensorSeparation

open _root_.LinearMap _root_.TensorProduct _root_.Module

variable {k U V W : Type*} [AddCommGroup U] [AddCommGroup V]

/-- Let `R` be a principal ideal domain, `V` a torsion-free `R`-module and `f i` linear forms on
`U` whose only common zero is `0`. An element of `U ⊗ V` killed by all the maps
`u ⊗ v ↦ f i u • v` is `0`. -/
lemma New.tensor_eq_zero_of_separating {R : Type*} {ι : Sort*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Module R U] [Module R V] [IsTorsionFree R V] {f : ι → Dual R U}
    (hf : ∀ {a : U}, (∀ i : ι, f i a = 0) → a = 0) (Z : U ⊗[R] V)
    (hZ : ∀ i : ι, lift (lsmul R V ∘ₗ f i) Z = 0) :
    Z = 0 := by
  -- `Z` comes from `U ⊗ S` for a finitely generated `S ≤ V`, which is free; write
  -- `Z = ∑ j, c j ⊗ e j` in a basis `e` of `S`. Applying `u ⊗ v ↦ f i u • v` gives a relation among
  -- the `e j`, so every `f i (c j)` vanishes, hence every `c j` does.
  obtain ⟨S, hS, Z', rfl⟩ :
      ∃ S : Submodule R V, Module.Finite R S ∧ ∃ Z' : U ⊗[R] S, lTensor U S.subtype Z' = Z := by
    simpa using exists_finite_submodule_right_of_setFinite {Z}
  let e : Basis (Fin (finrank R S)) R S := finBasis R S
  obtain ⟨c, rfl⟩ := Z'.eq_repr_basis_right e
  have h_relation (i : ι) : ∑ j : Fin (finrank R S), f i (c j) • e j = 0 := by
    simpa [c.sum_fintype, Subtype.ext_iff] using hZ i
  have hc : c = 0 := Finsupp.ext fun j ↦
    hf fun i ↦ Fintype.linearIndependent_iff.1 e.linearIndependent _ (h_relation i) j
  simp [hc]

end TensorSeparation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.FibreMeasure
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures below a fibre measure

Let `π : X → B` be a map, `μ` a measure on `X` and `ν` a measure on `B`. For a submersion of
manifolds with smooth positive measures, the fibre measures `dμ / dν` on the fibres of `π` are
determined by two properties: integrating over the fibres and then against `ν` is integrating
against `μ`, and the fibre integrals of a continuous function of compact support are continuous on
`B`. This file does not construct them. It defines the relation of being at most the fibre measure
over a point and proves that it is kept by the usual operations on measures and maps.

* `New.LeFibreMeasure`: a measure `l` is at most the fibre measure over a point `b`.
* `New.LeFibreMeasure.of_coordinates`: a parametrisation `ψ t p` of a part of `X` with
  `π (ψ t p) = t` and a weight `w t p`, both continuous at `t = b` and dominated by `μ`, give such a
  measure.
* `New.LeFibreMeasure.trans`: the relation for a pair of maps follows from the relations for the two
  steps, the second map being continuous.
* `New.LeFibreMeasure.map_prod`: the relation is kept by a family of maps that respect `π`.

## Relation to the literature

Fibre measures: Weil, Sur la formule de Siegel dans la théorie des groupes classiques, no. 6.
-/

namespace New

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Topology _root_.Set _root_.ENNReal

variable {X X' B B' P : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace X']
  [MeasurableSpace X'] [TopologicalSpace B] [MeasurableSpace B] [TopologicalSpace B']
  [MeasurableSpace B'] [MeasurableSpace P]

omit [MeasurableSpace X] in
/-- Fatou's lemma with a parameter: if `F x` is measurable for every `x` and `F · p` is lower
semicontinuous at `x₀` for almost every `p`, then `x ↦ ∫ F x dρ` is lower semicontinuous at
`x₀`. -/
theorem lowerSemicontinuousAt_lintegral [FirstCountableTopology X] {ρ : Measure P}
    {F : X → P → ℝ≥0∞} {x₀ : X} (h_meas : ∀ x : X, Measurable (F x))
    (h_lsc : ∀ᵐ p : P ∂ρ, LowerSemicontinuousAt (F · p) x₀) :
    LowerSemicontinuousAt (fun x : X ↦ ∫⁻ p : P, F x p ∂ρ) x₀ := by
  rw [lowerSemicontinuousAt_iff_le_liminf]
  calc ∫⁻ p, F x₀ p ∂ρ ≤ ∫⁻ p, liminf (F · p) (𝓝 x₀) ∂ρ :=
        lintegral_mono_ae (h_lsc.mono fun _ ↦ lowerSemicontinuousAt_iff_le_liminf.1)
    _ ≤ liminf (fun x ↦ ∫⁻ p, F x p ∂ρ) (𝓝 x₀) := lintegral_liminf_le h_meas

/-- Let `ν` be locally finite and positive on nonempty open sets. A function that is lower
semicontinuous at `b`, and whose mean for `ν` over every open set contained in some fixed
neighbourhood of `b` is at most `C`, is at most `C` at `b`. -/
theorem le_of_setLIntegral_le [OpensMeasurableSpace B] {ν : Measure B} [ν.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure ν] {A : B → ℝ≥0∞} {b : B} {C : ℝ≥0∞} (hA : LowerSemicontinuousAt A b)
    (h_mean : ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S → ∫⁻ t : B in S, A t ∂ν ≤ C * ν S) :
    A b ≤ C := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨S, ⟨hb, hS_open⟩, hS_mean, hS_lt, hS_fin⟩ : ∃ S : Set B, (b ∈ S ∧ IsOpen S) ∧
      (IsOpen S → ∫⁻ t in S, A t ∂ν ≤ C * ν S) ∧ S ⊆ {t | c < A t} ∧ ν S < ∞ :=
    (h_mean.and ((eventually_smallSets_subset.2 (hA c hc)).and
      (ν.finiteAt_nhds b).eventually)).exists_mem_basis_of_smallSets (nhds_basis_opens b)
  refine (ENNReal.mul_le_mul_iff_left (hS_open.measure_ne_zero ν ⟨b, hb⟩) hS_fin.ne).1 ?_
  calc c * ν S = ∫⁻ _ in S, c ∂ν := (setLIntegral_const S c).symm
    _ ≤ ∫⁻ t in S, A t ∂ν := setLIntegral_mono' hS_open.measurableSet fun t ht ↦ (hS_lt ht).le
    _ ≤ C * ν S := hS_mean hS_open

/-- The measure `l` is at most the fibre measure `dμ / dν` of the map `π : X → B` over the point
`b`: for a lower semicontinuous `K ≥ 0`, a bound `∫_{π ∈ S} K dμ ≤ C ν(S)` for all open sets `S`
contained in some fixed neighbourhood of `b` gives `∫ K dl ≤ C`. -/
def LeFibreMeasure (μ : Measure X) (ν : Measure B) (π : X → B) (b : B) (l : Measure X) : Prop :=
  ∀ K : X → ℝ≥0∞, LowerSemicontinuous K → ∀ C : ℝ≥0∞,
    (∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S → ∫⁻ x : X in π ⁻¹' S, K x ∂μ ≤ C * ν S) →
    ∫⁻ x : X, K x ∂l ≤ C

namespace LeFibreMeasure

variable {μ μ' l l' : Measure X} {ν : Measure B} {ν' : Measure B'} {π π' : X → B} {b : B}

/-- Let `(t, p) ↦ ψ t p`, for `t` in a neighbourhood `V` of `b`, parametrise a part of `X` so that
`π (ψ t p) = t` for almost every `p` with `w t p ≠ 0` and `μ` is at least `w t p dν(t) dρ(p)` there.
If `ψ` and `w` are continuous in `t` at `b` for almost every `p`, then the image of `w b p dρ(p)`
under `ψ b` is at most the fibre measure `dμ / dν` of `π` over `b`, in the sense of
`LeFibreMeasure`: a bound `C ν(S)` on the integrals over small `π ⁻¹' S` of a lower semicontinuous
`K ≥ 0` bounds its integral for this image by `C`. -/
theorem of_coordinates [OpensMeasurableSpace X] [OpensMeasurableSpace B] [FirstCountableTopology B]
    [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P} [SFinite ρ]
    {ψ : B → P → X} {w : B → P → ℝ≥0∞} {V : Set B} (hπ : Measurable π)
    (hψ : Measurable ψ.uncurry) (hw : Measurable w.uncurry) (hV : V ∈ 𝓝 b)
    (h_fibre : ∀ t ∈ V, ∀ᵐ p : P ∂ρ, w t p ≠ 0 → π (ψ t p) = t)
    (h_cont : ∀ᵐ p : P ∂ρ, ContinuousAt (ψ · p) b ∧ ContinuousAt (w · p) b)
    (h_le : ∀ K : X → ℝ≥0∞, Measurable K →
      ∫⁻ t : B in V, ∫⁻ p : P, w t p * K (ψ t p) ∂ρ ∂ν ≤ ∫⁻ x : X, K x ∂μ) :
    LeFibreMeasure μ ν π b ((ρ.withDensity (w b)).map (ψ b)) := by
  -- The fibre integral `A t` of `K` is lower semicontinuous at `b`, and its integral over a small
  -- open set `S` is at most the integral of `K` over `π ⁻¹' S`.
  intro K hK C hC
  let A (t : B) : ℝ≥0∞ := ∫⁻ p, w t p * K (ψ t p) ∂ρ
  have hK_meas : Measurable K := hK.measurable
  have hA : LowerSemicontinuousAt A b := by
    refine lowerSemicontinuousAt_lintegral (by fun_prop) (h_cont.mono fun p ⟨hψ_cont, hw_cont⟩ ↦ ?_)
    rw [lowerSemicontinuousAt_iff_le_liminf]
    calc w b p * K (ψ b p) ≤ liminf (w · p) (𝓝 b) * liminf (fun t ↦ K (ψ t p)) (𝓝 b) :=
          mul_le_mul' hw_cont.tendsto.liminf_eq.ge
            (lowerSemicontinuousAt_iff_le_liminf.1 ((hK _).comp hψ_cont))
      _ ≤ liminf (fun t ↦ w t p * K (ψ t p)) (𝓝 b) := ENNReal.le_liminf_mul
  rw [lintegral_map hK_meas hψ.of_uncurry_left,
    lintegral_withDensity_eq_lintegral_mul _ hw.of_uncurry_left (by fun_prop)]
  show A b ≤ C
  refine le_of_setLIntegral_le (ν := ν) hA ?_
  filter_upwards [hC, eventually_smallSets_subset.2 hV] with S hS hS_sub hS_open
  have hπS : MeasurableSet (π ⁻¹' S) := hπ hS_open.measurableSet
  calc ∫⁻ t in S, A t ∂ν = ∫⁻ t in S, ∫⁻ p, w t p * (π ⁻¹' S).indicator K (ψ t p) ∂ρ ∂ν := by
        refine setLIntegral_congr_fun hS_open.measurableSet fun t ht ↦ lintegral_congr_ae ?_
        filter_upwards [h_fibre t (hS_sub ht)] with p hp
        by_cases h_zero : w t p = 0
        · simp [h_zero]
        · simp [hp h_zero, ht]
    _ ≤ ∫⁻ t in V, ∫⁻ p, w t p * (π ⁻¹' S).indicator K (ψ t p) ∂ρ ∂ν := lintegral_mono_set hS_sub
    _ ≤ ∫⁻ x, (π ⁻¹' S).indicator K x ∂μ := h_le _ (hK_meas.indicator hπS)
    _ ≤ C * ν S := (lintegral_indicator hπS K).trans_le (hS hS_open)

/-- If `μ` is the image of `ν × ρ` under a map `φ`, continuous in the first variable at `b`, with
`π (φ (t, p)) = t`, then the image of `ρ` under `φ (b, ·)` is at most the fibre measure
`dμ / dν` of `π` over `b`, in the sense of `LeFibreMeasure`: a bound `C ν(S)` on the integrals over
small `π ⁻¹' S` of a lower semicontinuous `K ≥ 0` bounds its integral for this image by `C`. -/
theorem of_measurePreserving [OpensMeasurableSpace X] [OpensMeasurableSpace B]
    [FirstCountableTopology B] [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P}
    [SFinite ρ] {φ : B × P → X} (hφ : MeasurePreserving φ (ν.prod ρ) μ) (hπ : Measurable π)
    (h_fibre : ∀ (t : B) (p : P), π (φ (t, p)) = t)
    (h_cont : ∀ p : P, ContinuousAt (fun t : B ↦ φ (t, p)) b) :
    LeFibreMeasure μ ν π b (ρ.map fun p : P ↦ φ (b, p)) := by
  -- Take `ψ t p = φ (t, p)` and the weight `1`.
  rw [← withDensity_one (μ := ρ)]
  exact of_coordinates (ψ := fun t p ↦ φ (t, p)) (w := 1) hπ hφ.measurable measurable_const
    univ_mem (fun t _ ↦ .of_forall fun p _ ↦ h_fibre t p)
    (.of_forall fun p ↦ ⟨h_cont p, continuousAt_const⟩) fun K hK ↦ by
      simpa [← hφ.lintegral_comp hK] using
        (lintegral_prod _ (hK.comp hφ.measurable).aemeasurable).ge

/-- The relation `LeFibreMeasure`, of being at most the fibre measure, is kept when `π` is changed
on a `μ`-null set. -/
theorem congr (hl : LeFibreMeasure μ ν π b l) (hπ : π =ᵐ[μ] π') : LeFibreMeasure μ ν π' b l :=
  fun K hK C hC ↦ hl K hK C <| hC.mono fun S hS hS_open ↦
    (setLIntegral_congr (hπ.preimage S)).trans_le (hS hS_open)

/-- If `l` is at most the fibre measure `dμ / dν` of `π` over `b` (see `LeFibreMeasure`) and the
homeomorphism `e` of the base carries `ν` to `ν'`, then `l` is at most the fibre measure
`dμ / dν'` of `e ∘ π` over `e b`. -/
theorem comp_homeomorph [BorelSpace B] [BorelSpace B'] (hl : LeFibreMeasure μ ν π b l) (e : B ≃ₜ B')
    (he : MeasurePreserving e ν ν') : LeFibreMeasure μ ν' (e ∘ π) (e b) l := by
  intro K hK C hC
  refine hl K hK C (((e.continuous.tendsto b).image_smallSets.eventually hC).mono
    fun S hS hS_open ↦ ?_)
  have h_bound : ∫⁻ x in e ∘ π ⁻¹' (e '' S), K x ∂μ ≤ C * ν' (e '' S) := hS (e.isOpenMap S hS_open)
  rwa [← he.measure_preimage_emb e.measurableEmbedding, preimage_comp,
    preimage_image_eq S e.injective] at h_bound

/-- Fibre measures in two steps. If `l` is at most the fibre measure `dμ / dν` of `π` over `b`, and
`l'` is at most the fibre measure `dl / dν'` of a continuous map `π₂` over `b'`, then `l'` is at
most the fibre measure `dμ / d(ν × ν')` of `(π, π₂)` over `(b, b')` (see `LeFibreMeasure`). -/
theorem trans {π₂ : X → B'} {b' : B'} [SFinite ν'] [OpensMeasurableSpace X]
    (hl : LeFibreMeasure μ ν π b l) (hl' : LeFibreMeasure l ν' π₂ b' l') (hπ₂ : Continuous π₂) :
    LeFibreMeasure μ (ν.prod ν') (fun x : X ↦ (π x, π₂ x)) (b, b') l' := by
  -- For small open `S` and `S'` the hypothesis at `S ×ˢ S'` bounds the integral of `K` cut off by
  -- `π₂ ⁻¹' S'`, a lower semicontinuous function, over `π ⁻¹' S`.
  intro K hK C hC
  obtain ⟨V, hV, h_sub⟩ := eventually_smallSets.1 hC
  obtain ⟨W, hW, W', hW', h_prod⟩ := mem_nhds_prod_iff.1 hV
  refine hl' K hK C ((eventually_smallSets_subset.2 hW').mono fun S' hS' hS'_open ↦ ?_)
  have h_open : IsOpen (π₂ ⁻¹' S') := hS'_open.preimage hπ₂
  have h_lsc : LowerSemicontinuous ((π₂ ⁻¹' S').indicator K) := fun x c hc ↦ by
    have hx : x ∈ π₂ ⁻¹' S' := mem_of_indicator_ne_zero hc.ne_zero
    filter_upwards [hK x c (by simpa [hx] using hc), h_open.mem_nhds hx] with y hy hy_mem
    simpa [hy_mem] using hy
  rw [← lintegral_indicator h_open.measurableSet]
  refine hl _ h_lsc _ ((eventually_smallSets_subset.2 hW).mono fun S hS hS_open ↦ ?_)
  calc ∫⁻ x in π ⁻¹' S, (π₂ ⁻¹' S').indicator K x ∂μ
      = ∫⁻ x in (fun x ↦ (π x, π₂ x)) ⁻¹' S ×ˢ S', K x ∂μ := by
        rw [lintegral_indicator h_open.measurableSet, restrict_restrict h_open.measurableSet,
          mk_preimage_prod, inter_comm]
    _ ≤ C * ν.prod ν' (S ×ˢ S') := h_sub _ (by grw [hS, hS', h_prod]) (hS_open.prod hS'_open)
    _ = C * ν' S' * ν S := by rw [prod_prod, mul_comm (ν S), mul_assoc]

/-- Let `x ↦ φ (p, x)` be a measurable family of continuous maps `X → X'` with
`π₀ (φ (p, x)) = π x`. If `l` is at most the fibre measure of `π` for `μ` over `b` (see
`LeFibreMeasure`), then the image of `ρ × l` under `φ` is at most the fibre measure of `π₀` for the
image of `ρ × μ` over `b`. -/
theorem map_prod [OpensMeasurableSpace X'] [OpensMeasurableSpace B] [FirstCountableTopology X]
    [SFinite μ] [SFinite l] {ρ : Measure P} [SFinite ρ] {φ : P × X → X'} {π₀ : X' → B}
    (hl : LeFibreMeasure μ ν π b l) (hφ : Measurable φ)
    (h_cont : ∀ p : P, Continuous fun x : X ↦ φ (p, x)) (hπ₀ : Measurable π₀)
    (h_comm : ∀ (p : P) (x : X), π₀ (φ (p, x)) = π x) :
    LeFibreMeasure ((ρ.prod μ).map φ) ν π₀ b ((ρ.prod l).map φ) := by
  -- Apply the hypothesis to the integral of `K` over the family.
  intro K hK C hC
  have hK_meas : Measurable K := hK.measurable
  have h_lsc : LowerSemicontinuous fun x ↦ ∫⁻ p, K (φ (p, x)) ∂ρ := fun x ↦
    lowerSemicontinuousAt_lintegral (by fun_prop) (.of_forall fun p ↦ hK.comp (h_cont p) x)
  rw [lintegral_map hK_meas hφ, lintegral_prod_symm' _ (by fun_prop)]
  refine hl _ h_lsc C (hC.mono fun S hS hS_open ↦ ?_)
  have h_pre : φ ⁻¹' (π₀ ⁻¹' S) = univ ×ˢ (π ⁻¹' S) := Set.ext fun ⟨p, x⟩ ↦ by simp [h_comm]
  calc ∫⁻ x in π ⁻¹' S, ∫⁻ p, K (φ (p, x)) ∂ρ ∂μ
      = ∫⁻ x in π₀ ⁻¹' S, K x ∂(ρ.prod μ).map φ := by
        rw [setLIntegral_map (hπ₀ hS_open.measurableSet) hK_meas hφ, h_pre, ← prod_restrict,
          restrict_univ, lintegral_prod_symm' _ (by fun_prop)]
    _ ≤ C * ν S := hS hS_open

/-- If `l` is at most the fibre measure of `π₀ ∘ φ` for `μ` over `b` (see `LeFibreMeasure`), with
`φ` continuous, then the image of `l` under `φ` is at most the fibre measure of `π₀` for the image
of `μ` over `b`. -/
theorem map [OpensMeasurableSpace X'] [OpensMeasurableSpace B] {φ : X → X'} {π₀ : X' → B}
    (hl : LeFibreMeasure μ ν (π₀ ∘ φ) b l) (hφ : Measurable φ) (h_cont : Continuous φ)
    (hπ₀ : Measurable π₀) : LeFibreMeasure (μ.map φ) ν π₀ b (l.map φ) := by
  intro K hK C hC
  rw [lintegral_map hK.measurable hφ]
  exact hl _ (hK.comp h_cont) C <| hC.mono fun S hS hS_open ↦
    (setLIntegral_map (hπ₀ hS_open.measurableSet) hK.measurable hφ).ge.trans (hS hS_open)

end LeFibreMeasure

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.IntegralOperators
attribute [-instance] _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Product measures, layer cake bounds, cocompact subgroups and L² bounds of integral operators

This file rearranges the coordinates of finite powers of a σ-finite measure space, bounds integrals
of negative powers under polynomial volume growth by a layer cake argument, shows that continuous
functions on a group G that are left invariant under a cocompact subgroup Γ are integrable for
finite measures on G, and passes L² bounds of integral operators with measurable, integrable kernels
to finite products. It also contains Tonelli's theorem for finite products, products of cocompact
subgroups, and two small constructions, `New.padTuple` and `New.unitOrOne`.

Among the imported notions in the statements are `Subgroup.FixesLeft Γ F`, meaning `F (γ g) = F g`
for `γ ∈ Γ`, and the following.

* `Subgroup.IsCocompact Γ`: some compact set `C ⊆ G` meets every orbit `Γg`.

## Main definitions and results

* `New.lintegral_rpow_neg_le_of_measure_sublevel_le`: if the sublevel sets `{u ≤ R}` of a measurable
  function `u ≥ 1` have measure at most `(K R^e)^d V`, with `K ≥ 0`, then the integral of `u^(-A)`
  has an explicit bound for `A > e d`. The measure is arbitrary, so the result also bounds sums
  (counting measure). For finite `V`, `New.integrable_rpow_neg_of_measure_sublevel_le` and
  `New.integral_rpow_neg_le_of_measure_sublevel_le` are the forms for the Bochner integral;
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le` joins them.
* `New.integrable_of_isCocompact`: continuous left Γ-invariant functions are integrable for finite
  measures on G.
* `New.IsL2Contraction`: a finite family of kernels defines an operator of norm at most one between
  two `L²` spaces, tested on bounded measurable functions. By `New.IsL2Contraction.pi`, the bound
  passes to the product of finitely many such families, for σ-finite measures and measurable kernels
  that are integrable in the last variable.
-/

/-! ## Regrouping, currying and flipping coordinates of product measures -/

/-! ## A layer cake bound for negative powers -/

/-! ## Cocompact subgroups -/

/-! ## Tonelli for products, L² contractions, padded tuples and units -/

section IntegralOperators

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fin _root_.Fintype

namespace New

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace X] [Monoid A]

/-- Tonelli's theorem for a finite product: the integral of `∏ i, f i (x i)` over the product
measure is the product of the integrals, for σ-finite measures and measurable `f i` with values
in `[0, ∞]`. -/
lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i : ι, MeasurableSpace (X i)]
    (μ : ∀ i : ι, Measure (X i)) [∀ i : ι, SigmaFinite (μ i)] {f : ∀ i : ι, X i → ENNReal}
    (hf : ∀ i : ι, Measurable (f i)) :
    ∫⁻ x : (i : ι) → X i, ∏ i : ι, f i (x i) ∂Measure.pi μ = ∏ i : ι, ∫⁻ x : X i, f i x ∂μ i := by
  classical
  rcases isEmpty_or_nonempty ((i : ι) → X i) with h_empty | ⟨⟨x₀⟩⟩
  · -- some factor `X i` is empty, and both sides vanish
    obtain ⟨i, hi⟩ := isEmpty_pi.1 h_empty
    rw [lintegral_of_isEmpty, Finset.prod_eq_zero (Finset.mem_univ i) (lintegral_of_isEmpty _ _)]
  -- Integrate out one coordinate at a time: induction on the set `s` of factors. The coordinates
  -- outside `s` are held at the point `x₀`.
  have h_marginal (s : Finset ι) :
      (∫⋯∫⁻_s, (fun x : (j : ι) → X j ↦ ∏ i ∈ s, f i (x i)) ∂μ) x₀ =
        ∏ i ∈ s, ∫⁻ x : X i, f i x ∂μ i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      -- integrate over `x i` first: the other factors do not depend on it and come out
      have h_inner (x : (j : ι) → X j) :
          ∫⁻ t : X i, ∏ j ∈ insert i s, f j (Function.update x i t j) ∂μ i =
            (∫⁻ t : X i, f i t ∂μ i) * ∏ j ∈ s, f j (x j) := by
        simp +contextual [Finset.prod_insert hi, Function.update_of_ne,
          ne_of_mem_of_not_mem _ hi, lintegral_mul_const _ (hf i)]
      rw [lmarginal_insert' _ (by fun_prop) hi, Finset.prod_insert hi, ← ih]
      simp only [h_inner]
      exact lintegral_const_mul _ (by fun_prop)
  rw [lintegral_eq_lmarginal_univ x₀, h_marginal]

/-- The bound `‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ`; for `x = ∞` the left side is `0`. -/
lemma enorm_toReal_smul_le (x : ENNReal) (v : V) : ‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ := by
  cases x with
  | top => simp
  | coe r => simp [enorm_smul]

/-- If `f` is jointly measurable in `(x, y)` and `μ` is s-finite, then `x ↦ ∫ y, f x y ∂μ` is
measurable. -/
@[fun_prop]
lemma measurable_integral [SFinite μ] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : X → Y → V} (hf : Measurable ↿f) :
    Measurable fun x : X ↦ ∫ y : Y, f x y ∂μ :=
  hf.stronglyMeasurable.integral_prod_right.measurable

/-! ### `L²` bounds of integral operators -/

/-! ### Padded tuples and units -/

/-- The sequence indexed by `ℕ` that is the tuple `c` at indices below `n`, `t` at index `n`, and
`1` at indices above `n`. -/
def padTuple {C : Type*} {n : ℕ} [One C] (c : Fin n → C) (t : C) (a : ℕ) : C :=
  if h : a < n then c ⟨a, h⟩ else if a = n then t else 1

end New

end IntegralOperators
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.FrobeniusOrbits
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains two summation lemmas.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.card_selfAdjoint`: the size of a finite field with an involution that moves `√-1`.
* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `New.HasPrimitiveRoot5040.isSplit_of_two_mem` is the case of the hypothesis
  `New.HasPrimitiveRoot5040 E`.
* `New.exists_sq_eq_q_of_star_eq`: if moreover `E` contains `√-1`, such a place has norm
  `w.q = r ^ 2` with `r % 4 = 3`; `New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert` is the case
  of the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `New.HasPrimitiveRoot5040 E`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

/-! ## Integer powers with a sum as exponent -/

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open _root_.Polynomial _root_.FiniteField _root_.Nat _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- The image in `K` of a unit of a finite field with `q` elements has `(q - 1)`-st power `1`. -/
@[simp]
lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (Nat.card k - 1) = 1 := by
  simp [← map_pow, pow_card_sub_one_eq_one]

end New

/-! ## Sums over `ℤ/N` for `N` prime -/

/-- For a prime modulus `N`, every nonzero element of `ℤ/N` is a unit, so a sum over `ℤ/N` is its
term at `0` plus the sum over the units. -/
lemma New.sum_eq_add_sum_units {N : ℕ} [Fact N.Prime] {V : Type*} [AddCommMonoid V]
    (f : ZMod N → V) : ∑ c : ZMod N, f c = f 0 + ∑ c : (ZMod N)ˣ, f c.val := by
  simp [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Basic
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Abelian schemes: base change, finite kernels and constant functions

This file sets up abelian schemes over a base `S` in terms of `T`-points `T ⟶ A` in `Over S`,
written additively. It shows how points, sections and `O`-linear homomorphisms pass to a base
change. It proves that the kernel of a finite homomorphism into a separated commutative group scheme
over `Spec R` is `Spec S` for a finite `R`-algebra `S` (`New.Variety.exists_finite_kernel_ring`). It
also proves that global functions on the base change of an integral abelian scheme over a field to
an affine base are constant on the fibres (`New.Variety.hasConstFunctions_of_isPullback`).

## Main definitions and results

* `New.AddObj`, `New.ModuleObj O`: commutative group objects, and actions of a ring `O` on points.
* `New.IsGroupBaseChange`: base change, compatible with the group structure and the `O`-action;
  Mathlib's pullback carries both structures.
* `New.IsAbelianScheme`: smooth and proper, with surjective multiplication by every `m ≠ 0`.
  Divisibility is asked for where one usually asks for connected fibres.
* `New.Pic.atPoint`, `New.Pic.pairing`, `New.Pic.ParallelogramLaw`: for a class `c` in the Picard
  group `New.Pic` (written additively), its pull-back along a point, the pairing of two points, and
  the parallelogram law.

Notions from other files:
* `New.Pic.pull`: For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to
  the class of its pull-back.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

noncomputable section

/-! ## Abelian schemes, group base change and the Picard pairing -/

section AbelianScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

/-! ### Group objects, ring actions, base change, abelian schemes -/

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

variable {A B T X Y : Over S}
  {R : outParam Type}
  [CommRing R]
  (c : R)
  (f : A ⟶ B)

/-! ### Homomorphisms -/

variable {f}

/-! ### Structures on the pullback, and properties of morphisms over the base -/

variable (x y : T ⟶ A)
  (f : X ⟶ Y)
  (z : 𝟙_ (Over S) ⟶ A)

/-- Smoothness of relative dimension `d` is stable under base change: if `f : X ⟶ S` is smooth of
relative dimension `d`, so is the projection `X ×_S Y ⟶ Y` for any `g : Y ⟶ S`. -/
instance instSmoothOfRelativeDimensionSndScheme_solutions {X Y S : Scheme} {d : ℕ} (f : X ⟶ S) (g : Y ⟶ S) [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d (Limits.pullback.snd f g) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (.of_hasPullback f g)
    inferInstance

/-! ### Translations -/

end New

end AbelianScheme

/-!
## Points, sections and homomorphisms under base change

Throughout, `h : New.IsGroupBaseChange b p` says that `p` presents the group object `A'` over `S'`
as the base change of `A` along `b : S' ⟶ S`.
-/

/-!
## Kernels of finite homomorphisms

`New.AddObj B` makes `B` a commutative group object with zero section `ζ[B]`, and `New.specOver R S`
is `Spec S` as a scheme over `Spec R`.
-/

section KernelRing

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.AddMonObj

namespace New.Variety

variable {R : Type}
  [CommRing R]
  {A B : Over (Spec ⟨R⟩)}
  {f : A ⟶ B}

/-- The pull-back of an affine morphism `f` along a point `Spec C ⟶ Y` is `Spec` of a ring map
`C ⟶ P`. -/
lemma exists_isPullback_SpecMap {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom.{0} f] {C : CommRingCat}
    (i : Spec C ⟶ Y) :
    ∃ (P : CommRingCat) (φ : C ⟶ P) (j : Spec P ⟶ X),
      IsPullback j (Spec.map (R := C) (S := P) φ) f i := by
  -- The pull-back is affine over `Spec C`, so it is `Spec` of its ring of global sections.
  let e : Spec Γ(Limits.pullback f i, ⊤) ≅ Limits.pullback f i := (Scheme.isoSpec _).symm
  refine ⟨Γ(Limits.pullback f i, ⊤), Spec.preimage (e.hom ≫ Limits.pullback.snd f i),
    e.hom ≫ Limits.pullback.fst f i, ?_⟩
  exact .of_iso_pullback ⟨by simp [Limits.pullback.condition]⟩ e rfl (Spec.map_preimage _).symm

end New.Variety

end KernelRing

/-!
## Global functions on a base change of an abelian variety

`New.HasConstFunctions s` says that global sections of `X`, viewed as functions on ring-valued
points (`New.PointFn.ofSection`), are constant on the fibres of `s`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.PrincipalIdeles
attribute [-instance] _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one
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

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex

variable (E : Type*)
  {ι : Type*}
  [Field E]

@[simp]
lemma piUnits_val_apply_ne_zero (a : (ι → ℂ)ˣ) (x : ι) : a.val x ≠ 0 := (a.isUnit.apply x).ne_zero

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridPaths
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `New.GridPath`: a monotone path in one grid. `New.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `New.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `New.TwoGridPath.exists_turn`: every path but the last can be turned.
* `New.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.
-/

noncomputable section

namespace New

open _root_.Finset

/-- A monotone path in a grid from the node `(a₀, b₀)` to the node `(a, b)`: each step lowers the
second index or raises the first. -/
inductive GridPath (a₀ b₀ : ℕ) : ℕ → ℕ → Type
  /-- The path without steps. -/
  | nil : GridPath a₀ b₀ a₀ b₀
  /-- A path followed by the step from `(a, b + 1)` to `(a, b)`. -/
  | down {a b : ℕ} (p : GridPath a₀ b₀ a (b + 1)) : GridPath a₀ b₀ a b
  /-- A path followed by the step from `(a, b)` to `(a + 1, b)`. -/
  | right {a b : ℕ} (p : GridPath a₀ b₀ a b) : GridPath a₀ b₀ (a + 1) b

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- One path followed by another. -/
def append (p : GridPath a₀ b₀ a b) : ∀ {a' b' : ℕ}, GridPath a b a' b' → GridPath a₀ b₀ a' b'
  | _, _, nil => p
  | _, _, down q => (p.append q).down
  | _, _, right q => (p.append q).right

/-- The path down the first column, from `(0, m)` to `(0, b)`. -/
def column (hb : b ≤ m) : GridPath 0 m 0 b :=
  Nat.decreasingInduction (motive := fun b _ ↦ GridPath 0 m 0 b) (fun _ _ p ↦ p.down) nil hb

/-- The path along the row `m`, from `(0, m)` to `(a, m)`. -/
def row (m : ℕ) : ∀ a : ℕ, GridPath 0 m a m
  | 0 => nil
  | a + 1 => (row m a).right

/-- The unit squares between the first column and the steps down of a path, each named by its
corner with the least indices: the step from `(a, b + 1)` to `(a, b)` contributes the `(i, b)` with
`i < a`. -/
def squares : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (ℕ × ℕ)
  | _, _, nil => ∅
  | a, b, down p => p.squares ∪ range a ×ˢ {b}
  | _, _, right p => p.squares

/-- Along a path from `(a₀, b₀)` to `(a, b)` the first index does not fall and the second does
not grow. -/
lemma le_and_le (p : GridPath a₀ b₀ a b) : a₀ ≤ a ∧ b ≤ b₀ := by
  induction p <;> omega

end GridPath

/-- A path from `(m, 0)` to `(0, m)` by steps up or left, through the two grids. It meets the
diagonal at `(l, l)` with `l = diagonalIndex`. Both halves are recorded as paths from `(0, m)` to
`(l, l)`: `half false` is the part after the diagonal read backwards, in the grid of the `Y`, where
`(a, b)` is `Y^a_b`, and `half true` is the part before the diagonal with the two indices
exchanged, in the grid of the `Ỹ`, where `(a, b)` is `Ỹ^b_a`. -/
structure TwoGridPath (m : ℕ) where
  /-- The index `l` of the node `(l, l)` at which the path meets the diagonal. -/
  diagonalIndex : ℕ
  /-- The halves in the two grids, each recorded as a path from `(0, m)` to the diagonal node. -/
  half : Bool → GridPath 0 m diagonalIndex diagonalIndex

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- The first path, through `(0, 0)`: it goes left from `Ỹ^m_0` to `Ỹ^0_0` and up from `Y^0_0` to
`Y^0_m`, so both halves are recorded as going down the first column. -/
def first (m : ℕ) : TwoGridPath m := ⟨0, fun _ : Bool ↦ .column m.zero_le⟩

/-- The last path, through `(m, m)`: it goes up from `Ỹ^m_0` to `Ỹ^m_m` and left from `Y^m_m` to
`Y^0_m`, so both halves are recorded as going along the row `m`. -/
def last (m : ℕ) : TwoGridPath m := ⟨m, fun _ : Bool ↦ .row m m⟩

/-- A path from `(m, 0)` to `(0, m)` meets the diagonal at a node with indices at most `m`. -/
lemma diagonalIndex_le (Γ : TwoGridPath m) : Γ.diagonalIndex ≤ m := (Γ.half false).le_and_le.2

end TwoGridPath

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.RootLemma
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.piUnits_val_apply_ne_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gauss filtrations, Stepanov's count and the root lemma

The group GL_k(W) acts on polynomials over R in variables x_{b,s} (b < k, s ∈ ℤ/N) through a
`New.FrobeniusCycle`: a power P of a prime p, ring maps ι_s : W → R with ι_{s+1} ≡ ι_s^P mod p,
and w in R with w² = p. The indices s ∈ ℤ/N are called letters and are alternately even and odd.
This file shows which monomials can carry the least w-adic order plus weight among all translates
of a polynomial.

* `New.stepanov_count`: Stepanov's count of zeros at the residue classes of a local ring.
* `New.IsRealFiltration`, `New.adicFiltration`, `New.gaussFiltration`: multiplicative filtrations
  indexed by ℝ, the w-adic one, and the Gauss filtration on polynomials with weighted variables.
* `New.FrobeniusCycle.RootAt`: a root and a letter, with the variables X_s, Y_s, the substitution
  that defines the auxiliary polynomial, and its expansions at the rational points.
* `New.FrobeniusCycle.defect_nonpos_of_extreme_term`: for weights that rise by an amount in [1/2, 1]
  from X_s to Y_s, a term of least order plus weight among all translates by SL₂(W) has defect at
  most 0 (see `New.FrobeniusCycle.defectWeight`).

The proof compares the degree of an auxiliary binary form with its zeros at the q + 1 rational
points of the projective line, in the affine coordinate t. For an extreme term it writes the defect
in the two variables X_s, Y_s of each letter, substitutes polynomials in t for them, and expands one
coefficient at infinity (which gives its degree) and at the q finite points.

Notions from other files:
* `New.FrobeniusCycle.polyAction`: the action of GL_k(W) on polynomials in the variables x_{b,s}; g
  sends x_{b,s} to ∑_c (g_s)_{cb} x_{c,s}, where g_s is ι_s(g) for even letters s and ι_s of the
  inverse transpose of g for odd s.
* `New.levi`: the Levi subgroup of a labelling τ of the indices, the matrices in GL_k(W) whose (i,j)
  entry vanishes whenever τ(i) ≠ τ(j).
* `New.FrobeniusCycle.rootVar`: for indices a, a' and a letter s, the variable (a',s) if s is even
  and (a,s) if s is odd.
* `New.FrobeniusCycle.defectWeight`: at a letter i along a root (a, a'), the weight of x_{b,s} is a
  signed multiple of P^((s - i) mod N) / (q - 1) at the variables X_s, Y_s and 0 elsewhere, plus 1
  at Y_i; the sum of these weights over a monomial is its defect.

## Notation

After the substitution the variable Y_s, s ≠ i, is kept by `mainSubst` as the variable
`X (D.varY s)` of the letter s. The functions `RootAt.sign` and `RootAt.moveSign` carry the signs.

## Relation to the literature

The group SL₂(W), placed in two rows and columns of GL_k(W), acts on polynomials in a circle of
variable sets, alternately by Frobenius twists and by inverse transposes, and a term that is least
for valuation plus a suitable weight among all translates has exponents obeying linear inequalities.
Other files use them to bound the elementary divisors of the Hecke operator. Twisted Dickson forms
on Frobenius twists of symmetric powers, weight inequalities via the Lang map, and the count of
zeros against degree are known in the literature. Related work: Ghate–Jana, Modular representations
of GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of
G-zips, 2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.
-/

namespace New

open _root_.Polynomial _root_.IsLocalRing _root_.Function in
/-- Stepanov's count. Let `W` be a local ring with `q` residue classes and `ι : W → R` a ring map.
If a non-zero polynomial `Φ` over `R` is divisible by `(X - ι x) ^ E` for every `x` in `W` (that
is, `X ^ E` divides `Φ(X + ι x)`), then `E * q ≤ deg Φ`. -/
lemma stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
  -- Lift the residue classes to points `a x` of `R` with unit differences. The coprime polynomials
  -- `(X - a x) ^ E` all divide `Φ`, hence so does their product, monic of degree `E q`.
  cases fintypeOrInfinite (ResidueField W) with
  | inr _ => simp [Nat.card_eq_zero_of_infinite (α := ResidueField W)]
  | inl _ =>
  have : Nontrivial R := Nontrivial.of_polynomial_ne hΦ
  let a (x : ResidueField W) : R := ι (surjInv residue_surjective x)
  have h_unit (x y : ResidueField W) (hxy : x ≠ y) : IsUnit (a x - a y) := by
    rw [← map_sub]
    exact .map ι (by simpa [sub_eq_zero, ← residue_ne_zero_iff_isUnit, surjInv_eq] using hxy)
  have h_dvd : ∏ x : ResidueField W, (X - C (a x)) ^ E ∣ Φ := Fintype.prod_dvd_of_coprime
    (fun x y hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (h_unit x y hxy)).pow)
    fun x ↦ X_sub_C_pow_dvd_iff.2 (h_zero _)
  have h_monic : (∏ x : ResidueField W, (X - C (a x))).Monic := monic_prod_X_sub_C a _
  by_contra! h_lt
  exact (h_monic.pow E).not_dvd_of_natDegree_lt hΦ (by simpa [h_monic.natDegree_pow] using h_lt)
    (by rwa [← Finset.prod_pow])

/-! ### Filtrations and Gauss weights -/

open _root_.MvPolynomial _root_.Matrix _root_.Finsupp _root_.SetLike _root_.Nat _root_.Ideal.Quotient _root_.AddSubgroup

/-! ### One root and one letter -/

/-! ### Consequences -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.FrobeniusFactors
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.piUnits_val_apply_ne_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The substitution by Frobenius powers of generic matrices; weight and defect

Fix a Frobenius cycle `T` (`New.FrobeniusCycle`; letters `s : ZMod N`, even or odd, `P` a power of
the prime `p`, `q = P ^ N`, `w ^ 2 = p`). The twists `T.embedding s g` are not algebraic in `g`, but
modulo `p` they are entrywise powers of one another. So we take one generic `k × k` matrix for each
letter (a copy) and let the copy `s - d`, `0 ≤ d ≤ ℓ`, act on the letter `s` through its entrywise
power `P ^ d`, or through the cofactor matrix of this power if `s` is odd; the last factor, `d = ℓ`,
acts on the deep variables only. The matrix of this substitution on forms is
`New.FrobeniusCycle.substitutionOperator` at the factors `New.FrobeniusCycle.frobGenericMatrix`.
Matrices act on vectors of coefficients, so they are the transposes of the matrices that are
substituted in the variables: the row index of an entry here is its column index there.

* `New.FrobeniusCycle.substitutionOperator_map_eq_conj`: conjugation of the factors by a block
  diagonal matrix.
* `New.FrobeniusCycle.copyWeight`: the weight of a monomial in the entries of all copies.
* `New.FrobeniusCycle.abs_defect_sub_copyWeight_le`: let `a' = a + 1`, `ℓ ≤ N` and
  `N n k (ℓ + 2) ≤ P ^ ℓ`, and take an entry in row `β` of the operator with `r = a'` at the factors
  `New.FrobeniusCycle.conjFrobGenericMatrix h` (the generic factors after a change of frame by `h`).
  If the coefficient of a monomial in it is not divisible by `w ^ c`, the weight of the monomial at
  the copy `i` is within `c* = 3 k c` of the defect of `β` at the letter `i + ℓ`.

A term of an entry of a product of matrices belongs to a path of indices. The weight of a step is a
difference of two scaled index weights (`New.FrobeniusCycle.scaledIndexWeight`) up to `1 / P ^ ℓ`,
so the weights telescope along a path and leave the scaled index weight of its last index, up to
`(ℓ + 2) / P ^ ℓ`. For an even letter this scaled index weight is `1 - 1 / q` times the defect
weight. For an odd letter the cofactor matrix changes its sign, which again gives this multiple of
the defect weight, and multiplies the loss by at most `k`. What remains, the defect divided by `q`,
has size at most `1`, as `2 n ≤ q`. `New.FrobeniusCycle.substitutionOperator_mem` carries this out
for all terms at once. An element has level `t` in a filtration `G` (`New.IsRealFiltration`) if it
lies in `G t`, and the levels of the entries are bounded from the levels of the factors. The main
filtrations used are `New.gaussFiltration (New.adicFiltration w) ω`: divisibility of coefficients by
powers of `w`, shifted by weights `ω` of the variables. They also absorb the error terms, which are
multiples of `p` (`New.FrobeniusCycle.conjFrobGenericMatrix_mem_gaussFiltration`). With `0` in place
of `w` the level bounds the weights of the monomials that occur.

Notions from other files:
* `New.FrobeniusCycle.deepIndicator`: the indicator of the deep variables `(b, s)`: it is `1` if `s`
  is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise.
* `New.FrobeniusCycle.defectWeight i a a'`: the weight of `(b, s)` is
  `± P ^ ((s - i) mod N) / (q - 1)` for `b = a, a'` (with the sign `+` at `a'` for even and at `a`
  for odd `s`, and `1` added to the positive weight at `s = i`), and `0` for other `b`. The defect
  of a monomial at the letter `i` is the sum of these weights over its variables.
* `New.exponentOf`: a family `β` of exponent vectors, one for each letter, as one exponent vector on
  the variables `(b, s)`.
* `New.levi W (New.twoBlock k r)`: the block diagonal matrices in `GL_k(W)` with blocks of sizes `r`
  and `k - r`.

## Notation

Here `h` is a matrix in `GL_k(W)`, not a form.
-/

noncomputable section

namespace New.FrobeniusCycle

open _root_.MvPolynomial _root_.Matrix _root_.Finsupp _root_.SetLike _root_.Ideal.Quotient _root_.Fintype _root_.Function _root_.List _root_.Nat _root_.List.Nat

variable {N k : ℕ}
  {W O R : Type}
  [NeZero N]
  [CommRing W]
  [IsLocalRing W]
  [CommRing O]
  [CommRing R]

/-! ### The substitution and the weights -/

/-- The adjugate commutes with conjugation: if `A B = 1`, then `B adj(A M B) A = adj(M)`. -/
lemma _root_.GRHReadable.New.mul_adjugate_conj_mul {A B : Matrix (Fin k) (Fin k) R} (hAB : A * B = 1)
    (M : Matrix (Fin k) (Fin k) R) : B * (A * M * B).adjugate * A = M.adjugate :=
  calc B * (A * M * B).adjugate * A
      = B * B.adjugate * M.adjugate * (A.adjugate * A) := by
        simp only [adjugate_mul_distrib, mul_assoc]
    _ = M.adjugate := by simp [mul_adjugate, adjugate_mul, smul_smul, ← det_mul, hAB]

/-! ### Levels of the entries in a filtration -/

/-! ### Degrees -/

end New.FrobeniusCycle

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.ElementaryDivisors.PieriCone
attribute [-instance] _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.piUnits_val_apply_ne_zero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Pieri cone, the step map and the slab: interlacing and volume of the cone

Vectors `ν` are real functions on pairs `(b, j)`, with `b` in `Fin k` and `j` a letter (in `ZMod N`
for the final volume formula). The step map `New.permStep` sends `ν` to signed gaps between
consecutive letters, twisted by permutations. The cone `New.pieriCone v P` is cut out by Pieri's
inequalities, one half of the interlacing inequalities between `ν` and `P` times its shift. The slab
`New.degreeSlab k D` is the set of nonnegative vectors whose sum at each letter `j` lies in the unit
interval `[D j - 1, D j]`, a product of slices of orthants.

## Main definitions and results

* `New.detOneSubPerm`: the determinant `det (1 - τ / q)` for a permutation `τ` of coordinates.
* `New.det_interlacing_indicator`: interlacing of two decreasing sequences is the determinant of a
  matrix of indicators.
* `New.volume_real_inter_degreeSlab_eq_signed_sum`, `New.prod_mul_volume_real_inter_degreeSlab`: for
  `P > 1`, a set whose preimage under `New.permStep` (with trivial permutations) is the cone fills a
  fraction of the slab given by a signed sum over permutations, equal to
  `∏ l < k, (q - 1) / (q ^ (l + 1) - 1)` with `q = P ^ N`.

The result serves the dimension bounds mod `p` from flags in
`New.UpperBound.ElementaryDivisors.DefectCount`.

## Notation

The Boolean `v j` selects the sign of the steps at the letter `j`: `+` for true, `-` for false. In
the application `v j` is true for even `j`.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

namespace New

section SignedCount

open _root_.Finset _root_.Matrix _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Equiv _root_.Fintype _root_.Set _root_.Equiv.Set _root_.Bornology _root_.Tuple _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Fin _root_.Matrix.Fin _root_.Equiv.Perm _root_.List

variable {k m : ℕ}

section StepMap

variable {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ)

/-- The step map. For permutations `σ j` of `Fin k`, one for each letter `j`, it is the linear map
`ν ↦ β` with `β (b, j) = ± (P * ν (b, j + 1) - ν (σ j b, j))`, the sign being `+` if `v j` is true
and `-` otherwise. The entries of `β` are the steps of `ν`. -/
@[simps!]
def permStep (σ : T → Equiv.Perm (Fin k)) : Module.End ℝ (Fin k × T → ℝ) :=
  LinearMap.pi fun x : Fin k × T ↦
    (if v x.2 then (1 : ℝ) else -1) • (P • .proj (x.1, x.2 + 1) - .proj (σ x.2 x.1, x.2))

/-- The slab: the vectors `β ≥ 0` whose degree `∑ b, β (b, j)` lies in `[D j - 1, D j]` for every
letter `j`. -/
def degreeSlab (k : ℕ) (D : T → ℝ) : Set (Fin k × T → ℝ) :=
  {β : Fin k × T → ℝ | 0 ≤ β ∧ ∀ j : T, ∑ b : Fin k, β (b, j) ∈ Set.Icc (D j - 1) (D j)}

/-- The Pieri cone: the vectors `ν` such that, for all `j` and `b`,
`P * ν (b + 1, j + 1) ≤ ν (b, j)` if `v j` is true, and `ν (b + 1, j) ≤ P * ν (b, j + 1)`
otherwise. -/
def pieriCone : Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    ∀ (j : T) (b b' : Fin k), b.val + 1 = b' →
      permStep v P 1 ν ((if v j then b' else b), j) ≤ ν (b, j) - ν (b', j)}

/-- The set of `ν` whose steps have degrees `∑ b, permStep v P 1 ν (b, j)` in `[D j - 1, D j]` and
such that, after block `j` of `ν` is rearranged by `τ j`, the image under `permStep v P σ` has
positive entries and lies in `Y`. -/
def positiveStepSet (D : T → ℝ) (σ τ : T → Perm (Fin k)) (Y : Set (Fin k × T → ℝ)) :
    Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    (∀ j : T, ∑ b : Fin k, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)) ∧
      (∀ (j : T) (b : Fin k), 0 < permStep v P σ (ν ∘ prodCongrLeft τ) (b, j)) ∧
        permStep v P σ (ν ∘ prodCongrLeft τ) ∈ Y}

/-- For weakly decreasing `x` and `y` in `ℝ ^ k`, the matrix with `(b, c)` entry `1` if `y c < x b`
and `0` otherwise has determinant `1` if the two interlace, `x 0 > y 0 ≥ x 1 > y 1 ≥ ⋯`, and `0`
otherwise. -/
lemma det_interlacing_indicator {x y : Fin k → ℝ} (hx : Antitone x) (hy : Antitone y) :
    det (of fun b c : Fin k ↦ if y c < x b then (1 : ℝ) else 0) =
      if (∀ b : Fin k, y b < x b) ∧ ∀ b c : Fin k, b.val + 1 = c.val → x c ≤ y b then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, hb⟩ | h_none := exists_or_forall_not fun b : Fin k ↦ y 0 < x b.succ
    · -- If `y 0 < x b.succ`, rows `0` and `b.succ` consist of ones, and interlacing fails.
      have h_row_succ (c : Fin (k + 1)) : y c < x b.succ := (hy c.zero_le).trans_lt hb
      have h_row_zero (c : Fin (k + 1)) : y c < x 0 := (h_row_succ c).trans_le (hx b.succ.zero_le)
      rw [if_neg fun ⟨_, h_le⟩ ↦ (h_row_succ b.castSucc).not_ge (h_le b.castSucc b.succ rfl)]
      exact det_zero_of_row_eq b.succ_ne_zero (funext fun c ↦ by simp [h_row_succ, h_row_zero])
    · -- Otherwise column `0` vanishes below the top: expand along it.
      have h_expand : det (of fun b c : Fin (k + 1) ↦ if y c < x b then (1 : ℝ) else 0) =
          (if y 0 < x 0 then 1 else 0) *
            det (of fun b c : Fin k ↦ if y c.succ < x b.succ then (1 : ℝ) else 0) := by
        simp [det_succ_column_zero, sum_univ_succ, h_none]
        rfl
      rw [h_expand, ih (x := fun b ↦ x b.succ) (y := fun b ↦ y b.succ)
        (hx.comp_monotone strictMono_succ.monotone) (hy.comp_monotone strictMono_succ.monotone)]
      -- As every `x b.succ ≤ y 0`, interlacing is `y 0 < x 0` and interlacing of the tails.
      have h_split : ((∀ b : Fin (k + 1), y b < x b) ∧
            ∀ b c : Fin (k + 1), b.val + 1 = c.val → x c ≤ y b) ↔
          y 0 < x 0 ∧ (∀ b : Fin k, y b.succ < x b.succ) ∧
            ∀ b c : Fin k, b.val + 1 = c.val → x c.succ ≤ y b.succ := by
        simp [forall_fin_succ, fun b : Fin k ↦ not_lt.1 (h_none b), and_assoc]
      simp only [h_split, ite_zero_mul_ite_zero, mul_one]

omit [Add T] [One T] in
/-- The slab `degreeSlab k D` is bounded, where `D j` is a real number for each letter `j` of a
finite set `T`. -/
lemma isBounded_degreeSlab [Fintype T] (D : T → ℝ) : IsBounded (degreeSlab k D) := by
  -- A nonnegative entry is at most the degree of its block.
  refine (Metric.isBounded_Icc 0 fun x : Fin k × T ↦ D x.2).subset ?_
  rintro β ⟨h_nonneg, h_deg⟩
  exact ⟨h_nonneg, fun ⟨b, j⟩ ↦
    (single_le_sum (fun b' _ ↦ h_nonneg (b', j)) (Finset.mem_univ b)).trans (h_deg j).2⟩

omit [Add T] [One T] in
/-- The part of any set `Y` that lies in the slab `degreeSlab k D` is bounded. -/
lemma isBounded_inter_degreeSlab [Fintype T] (D : T → ℝ) (Y : Set (Fin k × T → ℝ)) :
    IsBounded (Y ∩ degreeSlab k D) :=
  (isBounded_degreeSlab D).subset inter_subset_right

end StepMap

/-- The determinant `det (1 - τ / q)`, where the permutation `τ` acts on `Fin k → ℝ` by permuting
coordinates, `x ↦ x ∘ τ`. -/
noncomputable def detOneSubPerm (q : ℝ) (τ : Perm (Fin k)) : ℝ :=
  (1 - q⁻¹ • funLeft ℝ ℝ τ : Module.End ℝ (Fin k → ℝ)).det

variable (P : ℝ)

/-- For linear maps `A : ℝ^ι → ℝ^κ` and `B : ℝ^κ → ℝ^ι`, the endomorphisms `1 - A B` and
`1 - B A` have the same determinant. -/
lemma det_one_sub_comp_comm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (B : (κ → ℝ) →ₗ[ℝ] ι → ℝ) :
    (1 - A ∘ₗ B).det = (1 - B ∘ₗ A).det := by
  rw [← det_toMatrix', ← det_toMatrix', map_sub, map_sub, toMatrix'_one, toMatrix'_one,
    toMatrix'_comp, toMatrix'_comp, det_one_sub_mul_comm]

/-- For `P > 1` the step map `permStep v P σ` has nonzero determinant. -/
lemma det_permStep_ne_zero (v : Fin (m + 1) → Bool) (hP : 1 < P)
    (σ : Fin (m + 1) → Equiv.Perm (Fin k)) :
    (permStep v P σ).det ≠ 0 := by
  intro h_det
  obtain ⟨ν, hν, h_ne⟩ := (Submodule.ne_bot_iff _).1 (bot_lt_ker_of_det_eq_zero h_det).ne'
  -- In the kernel `P • ν` only rearranges the entries of `ν`, so `P ‖ν‖ ≤ ‖ν‖`.
  have h_step (b : Fin k) (j : Fin (m + 1)) : P * ν (b, j + 1) = ν (σ j b, j) := by
    have h_entry : permStep v P σ ν (b, j) = 0 := congrFun (mem_ker.1 hν) (b, j)
    rw [permStep_apply] at h_entry; split_ifs at h_entry <;> linarith
  have h_eq : P • ν = ν ∘ fun x : Fin k × Fin (m + 1) ↦ (σ (x.2 - 1) x.1, x.2 - 1) := by
    ext ⟨b, j⟩
    simpa using h_step b (j - 1)
  have h_le : P * ‖ν‖ ≤ ‖ν‖ :=
    calc P * ‖ν‖ = ‖P • ν‖ := by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hP.le)]
      _ ≤ ‖ν‖ := (congrArg norm h_eq).trans_le (pi_norm_comp_le ν _)
  nlinarith [norm_pos_iff.2 h_ne]

/-- Let `P > 1`. The step map `permStep v P σ` takes `ν` to the vector with entries
`± (P * ν (b, j + 1) - ν (σ j b, j))`, with `+` where `v j` is true, `-` where it is false, and
`j + 1` taken in `Fin (m + 1)`. Up to a constant that does not depend on `σ`, its determinant is
`detOneSubPerm (P ^ (m + 1)) σ̄ = det (1 - σ̄ / P ^ (m + 1))`, where `σ̄ = (ofFn σ).prod` is the
product `σ 0 * ⋯ * σ m`, acting by permuting coordinates. -/
lemma exists_det_permStep_eq (v : Fin (m + 1) → Bool) (hP : 1 < P) :
    ∃ c : ℝ, ∀ σ : Fin (m + 1) → Equiv.Perm (Fin k),
      (permStep v P σ).det = c * detOneSubPerm (P ^ (m + 1)) (ofFn σ).prod := by
  -- Factor the step map. `E` is the signed shift `ν_j ↦ ± ν_(j+1)` and `N` the triangular map
  -- `ν_j ↦ P ν_j - ν_(j-1)` with `ν_(-1) = 0`; neither depends on `σ`.
  let E : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) := permStep v 1 1 - permStep v 0 1
  let N : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) :=
    P • 1 - .pi fun x : Fin k × Fin (m + 1) ↦
      Fin.cases 0 (fun j : Fin m ↦ proj (x.1, j.castSucc)) x.2
  refine ⟨E.det * N.det, fun σ ↦ ?_⟩
  -- `G` permutes block `j` by `σ_0 ⋯ σ_(j-1)`, which moves all the twist to the last step. There
  -- `A` reads the last block through `σ̄`, and `N ∘ B` places a vector in block `0`.
  let π : Perm (Fin k × Fin (m + 1)) := prodCongrLeft fun j ↦ partialProd σ j.castSucc
  let G : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) := toLin' (permMatrix ℝ π)
  let A : (Fin k × Fin (m + 1) → ℝ) →ₗ[ℝ] Fin k → ℝ :=
    funLeft ℝ ℝ fun b ↦ (partialProd σ (last (m + 1)) b, last m)
  let B : (Fin k → ℝ) →ₗ[ℝ] Fin k × Fin (m + 1) → ℝ := pi fun x ↦ P⁻¹ ^ x.2.val.succ • proj x.1
  have h_E (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (j : Fin (m + 1)) :
      E ν (b, j) = (if v j then 1 else -1) * ν (b, j + 1) := by
    cases hv : v j <;> simp [E, hv]
  have h_G (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (j : Fin (m + 1)) :
      G ν (b, j) = ν (partialProd σ j.castSucc b, j) := by simp [G, π, permMatrix_mulVec]
  -- After `1 - B ∘ₗ A`, the map `N` subtracts the preceding block, read cyclically through `σ̄`.
  have h_N (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (i : Fin (m + 1)) :
      N ((1 - B ∘ₗ A) ν) (b, i) =
        P * ν (b, i) - Fin.cases (ν (partialProd σ (last (m + 1)) b, last m))
          (fun j : Fin m ↦ ν (b, j.castSucc)) i := by
    cases i using Fin.cases <;>
      simp [N, A, B, mul_sub, (zero_lt_one.trans hP).ne', pow_succ, mul_assoc]
  have h_factor : permStep v P σ * G = E * G * N * (1 - B ∘ₗ A) := by
    refine LinearMap.ext fun ν ↦ funext fun ⟨b, j⟩ ↦ ?_
    simp only [Module.End.mul_apply, permStep_apply, h_E, h_G, h_N]
    -- Compare the entries by `partialProd σ j.succ = partialProd σ j.castSucc * σ j`.
    cases j using lastCases <;> simp [← succ_last, partialProd_succ]
  have h_AB : (P ^ (m + 1))⁻¹ • funLeft ℝ ℝ (ofFn σ).prod = A ∘ₗ B :=
    LinearMap.ext fun x ↦ funext fun b ↦ by simp [A, B, partialProd, take_of_length_le]
  -- Cancel `det G = ± 1` and use `det (1 - B A) = det (1 - A B)`.
  have h_det : (permStep v P σ).det * G.det = E.det * G.det * N.det * (1 - B ∘ₗ A).det := by
    simp only [← map_mul, h_factor]
  rw [detOneSubPerm, h_AB, det_one_sub_comp_comm A B]
  exact mul_right_cancel₀ (show G.det ≠ 0 by simp [G]) (by linear_combination h_det)

/-- Change of variables for `P > 1`. The degree of a vector `β` at a letter `j` is `∑ b, β (b, j)`,
and `degreeSlab k D` is the set of `β ≥ 0` whose degree at each `j` lies in `[D j - 1, D j]`. The
set `positiveStepSet v P D σ τ Y` consists of the `ν` such that `permStep v P 1 ν` has its degrees
in these intervals and `permStep v P σ` sends `ν`, with block `j` rearranged by `τ j`, to a vector
of `Y` with positive entries. Its volume is the volume of `Y ∩ degreeSlab k D` divided by
`|det (permStep v P σ)|`. -/
lemma volume_positiveStepSet (v : Fin (m + 1) → Bool) (hP : 1 < P) (D : Fin (m + 1) → ℝ)
    (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
    volume (positiveStepSet v P D σ τ Y) =
      ENNReal.ofReal |(permStep v P σ).det|⁻¹ * volume (Y ∩ degreeSlab k D) := by
  let L : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) :=
    permStep v P σ * toLin' (permMatrix ℝ (prodCongrLeft τ))
  have hL (ν : Fin k × Fin (m + 1) → ℝ) : L ν = permStep v P σ (ν ∘ prodCongrLeft τ) := by
    simp [L, permMatrix_mulVec]
  have hL_det : L.det ≠ 0 := by simpa [L] using det_permStep_ne_zero P v hP σ
  -- The degrees do not see `σ` and `τ`.
  have h_deg (ν : Fin k × Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
      ∑ b : Fin k, L ν (b, j) = ∑ b : Fin k, permStep v P 1 ν (b, j) := by
    have h_sum (e : Perm (Fin k)) (i : Fin (m + 1)) : ∑ b, ν (e b, i) = ∑ b, ν (b, i) :=
      Equiv.sum_comp e fun b ↦ ν (b, i)
    have h_sum_mul : ∑ b, ν (τ j (σ j b), j) = ∑ b, ν (b, j) := h_sum (τ j * σ j) j
    cases hv : v j <;> simp [hL, hv, ← mul_sum, h_sum, h_sum_mul]
  have h_pre : positiveStepSet v P D σ τ Y = L ⁻¹' (Y ∩ degreeSlab k D ∩ {β | ∀ x, β x ≠ 0}) := by
    ext ν
    simp only [positiveStepSet, degreeSlab, ← hL, ← h_deg, Set.mem_preimage, Set.mem_inter_iff,
      mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Prod.forall]
    exact ⟨fun ⟨h_sum, h_pos, h_mem⟩ ↦
        ⟨⟨h_mem, fun b j ↦ (h_pos j b).le, h_sum⟩, fun b j ↦ (h_pos j b).ne'⟩,
      fun ⟨⟨h_mem, h_nonneg, h_sum⟩, h_ne⟩ ↦
        ⟨h_sum, fun j b ↦ (h_nonneg b j).lt_of_ne' (h_ne b j), h_mem⟩⟩
  -- The walls `β x = 0` are null.
  have h_walls : ∀ᵐ β : Fin k × Fin (m + 1) → ℝ, ∀ x, β x ≠ 0 :=
    ae_all_iff.2 fun x ↦ ae_eval_ne _ x 0
  rw [h_pre, addHaar_preimage_linearMap _ hL_det, measure_inter_conull h_walls]
  simp [L, abs_unit_intCast, abs_inv]

open _root_.Classical in
/-- Let `P ≥ 0` and let `τ j` sort block `j` of `ν` decreasingly, giving `ν'`. The step
`permStep v P σ ν (b, j)` is `± (P * ν (b, j + 1) - ν (σ j b, j))`, with `+` where `v j` is true,
`-` where it is false, and `j + 1` taken in `Fin (m + 1)`. The signs of `σ 0 * ⋯ * σ m`, summed over
the `σ` with all these steps positive, add up to `1` if the steps `permStep v P 1 ν'` are positive
and `ν'` lies in `pieriCone v P`, and to `0` otherwise. -/
lemma sum_sign_indicator_pos_eq_indicator_pieriCone (v : Fin (m + 1) → Bool) (hP : 0 ≤ P)
    {ν : Fin k × Fin (m + 1) → ℝ} {τ : Fin (m + 1) → Perm (Fin k)}
    (h_anti : ∀ j : Fin (m + 1), Antitone fun b : Fin k ↦ ν (τ j b, j)) :
    ∑ σ : Fin (m + 1) → Perm (Fin k),
        (if ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) then
          (sign (ofFn σ).prod : ℝ) else 0) =
      if (∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P 1 (ν ∘ prodCongrLeft τ) (b, j)) ∧
        ν ∘ prodCongrLeft τ ∈ pieriCone v P then 1 else 0 := by
  -- Both sides are the product over `j` of the determinants of the indicators of positive steps.
  -- `M j b' b` indicates that the step at `(b, j)` is positive if `σ j b = b'` (the transposition
  -- serves only as some permutation sending `b` to `b'`).
  let M (j : Fin (m + 1)) : Matrix (Fin k) (Fin k) ℝ :=
    of fun b' b ↦ if 0 < permStep v P (fun _ ↦ .swap b b') ν (b, j) then 1 else 0
  trans ∏ j, ((M j).reindex (τ j).symm (τ (j + 1)).symm).det
  · -- Expand the determinants; the signs of the `τ j` occur twice and cancel.
    have h_entries (σ : Fin (m + 1) → Perm (Fin k)) : ∏ j, ∏ b, M j (σ j b) b =
        if ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) then 1 else 0 := by
      simp [M, Fintype.prod_ite_zero]
    have h_sign (σ : Fin (m + 1) → Perm (Fin k)) :
        (sign (ofFn σ).prod : ℝ) = ∏ j, (sign (σ j) : ℝ) := by
      simp [map_list_prod, List.map_ofFn, List.prod_ofFn, prod_univ_succ]
    have h_cancel : ∏ j, (sign (τ j) : ℝ) * sign (τ (j + 1)) = 1 := by
      rw [prod_mul_distrib,
        (AddGroup.addRight_bijective 1).prod_comp fun j ↦ (sign (τ j) : ℝ), ← prod_mul_distrib]
      simp [← Int.cast_mul, ← Units.val_mul]
    calc
      _ = ∑ σ : Fin (m + 1) → Perm (Fin k),
            ∏ j, (sign (σ j) : ℝ) * ∏ b, M j (σ j b) b := by
          simp only [prod_mul_distrib, h_entries, h_sign, mul_ite, mul_one, mul_zero]
      _ = ∏ j, (M j).det := by simp only [det_apply', prod_univ_sum, piFinset_univ]
      _ = ∏ j, ((sign (τ j) : ℝ) * sign (τ (j + 1))) * (M j).det := by
          rw [prod_mul_distrib, h_cancel, one_mul]
      _ = ∏ j, ((M j).reindex (τ j).symm (τ (j + 1)).symm).det := by
          exact prod_congr rfl fun j _ ↦ by rw [Matrix.det_reindex]; simp
  · -- After sorting, each factor is an interlacing determinant.
    let ν' : Fin k × Fin (m + 1) → ℝ := ν ∘ prodCongrLeft τ
    have h_det (j : Fin (m + 1)) : ((M j).reindex (τ j).symm (τ (j + 1)).symm).det =
        if ∀ b : Fin k, 0 < permStep v P 1 ν' (b, j) ∧ ∀ b' : Fin k, b.val + 1 = b' →
            permStep v P 1 ν' ((if v j then b' else b), j) ≤ ν' (b, j) - ν' (b', j) then 1
        else 0 := by
      have h_anti_mul : Antitone fun b ↦ P * ν (τ (j + 1) b, j + 1) := (h_anti (j + 1)).const_mul hP
      by_cases hv : v j
      · have h_matrix : (M j).reindex (τ j).symm (τ (j + 1)).symm =
            (of fun b c : Fin k ↦
              if ν (τ j c, j) < P * ν (τ (j + 1) b, j + 1) then (1 : ℝ) else 0)ᵀ := by
          simp [M, ← ext_iff, hv]
        rw [h_matrix, det_transpose, det_interlacing_indicator h_anti_mul (h_anti j)]
        simp [ν', hv, forall_and]
      · have h_matrix : (M j).reindex (τ j).symm (τ (j + 1)).symm =
            of fun b c : Fin k ↦
              if P * ν (τ (j + 1) c, j + 1) < ν (τ j b, j) then (1 : ℝ) else 0 := by
          simp [M, ← ext_iff, hv]
        rw [h_matrix, det_interlacing_indicator (h_anti j) h_anti_mul]
        simp [ν', hv, forall_and, sub_add]
    simp only [h_det, Fintype.prod_boole]
    congr! 1
    simp only [ν', pieriCone, mem_ofPred_eq, forall_and]

/-- Counting in two ways at a point `ν`, for `P ≥ 0`. The cone `pieriCone v P` requires
`P * ν (b + 1, j + 1) ≤ ν (b, j)` where `v j` is true and `ν (b + 1, j) ≤ P * ν (b, j + 1)`
elsewhere. Let `Ω` pull back to this cone under `permStep v P 1`. The set
`positiveStepSet v P D σ τ Y` consists of the `ν` with `∑ b, permStep v P 1 ν (b, j)` in
`[D j - 1, D j]` for all `j` such that `permStep v P σ` sends `ν`, with each block `j` rearranged by
`τ j`, to a vector of `Y` with positive entries. Then the number of `τ` with `ν` in
`positiveStepSet v P D 1 τ Ω` equals the number of `σ` with `ν` in `positiveStepSet v P D σ 1 univ`,
each `σ` counted with the sign of `σ 0 * ⋯ * σ m`. -/
lemma sum_indicator_positiveStepSet {v : Fin (m + 1) → Bool} (hP : 0 ≤ P) (D : Fin (m + 1) → ℝ)
    {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P)
    (ν : Fin k × Fin (m + 1) → ℝ) :
    ∑ τ : Fin (m + 1) → Perm (Fin k), (positiveStepSet v P D 1 τ Ω).indicator (fun _ ↦ (1 : ℝ)) ν =
      ∑ σ : Fin (m + 1) → Perm (Fin k),
        (positiveStepSet v P D σ 1 univ).indicator (fun _ ↦ (sign (ofFn σ).prod : ℝ)) ν := by
  classical
  -- Only the `τ` that sorts every block of `ν` decreasingly can contribute on the left.
  let τ (j : Fin (m + 1)) : Perm (Fin k) := sort fun b ↦ -ν (b, j)
  have h_anti (j : Fin (m + 1)) : Antitone fun b : Fin k ↦ ν (τ j b, j) := fun b b' h_le ↦
    neg_le_neg_iff.1 (monotone_sort (fun b ↦ -ν (b, j)) h_le)
  have h_sort (τ' : Fin (m + 1) → Perm (Fin k)) (hτ' : ν ∈ positiveStepSet v P D 1 τ' Ω) :
      τ' = τ := by
    obtain ⟨-, h_pos, h_mem⟩ := hτ'
    -- A positive step bounded by `ν (τ' j b, j) - ν (τ' j b', j)` makes that difference positive.
    have h_desc (j : Fin (m + 1)) (b b' : Fin k) (h_succ : b.val + 1 = b') :
        ν (τ' j b', j) < ν (τ' j b, j) :=
      sub_pos.1 ((h_pos j (if v j then b' else b)).trans_le ((hΩ _).1 h_mem j b b' h_succ))
    exact funext fun j ↦ eq_sort_iff'.2 ((strictMono_iff_forall_covBy _).2 fun b b' h_cov ↦
      Prod.Lex.left _ _ (neg_lt_neg (h_desc j b b' h_cov.coe_fin.succ_eq)))
  rw [sum_eq_single τ fun τ' h_ne ↦ indicator_of_notMem (mt (h_sort τ') h_ne) _]
  by_cases h_deg : ∀ j, ∑ b, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)
  · have h_left : ν ∈ positiveStepSet v P D 1 τ Ω ↔
        (∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P 1 (ν ∘ prodCongrLeft τ) (b, j)) ∧
          ν ∘ prodCongrLeft τ ∈ pieriCone v P := by
      simp only [positiveStepSet, mem_ofPred_eq, h_deg, hΩ, implies_true, true_and]
    have h_right (σ : Fin (m + 1) → Perm (Fin k)) : ν ∈ positiveStepSet v P D σ 1 univ ↔
        ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) := by
      simp only [positiveStepSet, mem_ofPred_eq, h_deg, implies_true, true_and, Set.mem_univ,
        and_true, show ν ∘ prodCongrLeft (1 : Fin (m + 1) → Perm (Fin k)) = ν from rfl]
    simp only [indicator_apply, h_left, h_right]
    simpa using (sum_sign_indicator_pos_eq_indicator_pieriCone P v hP h_anti).symm
  · simp only [indicator_apply, positiveStepSet, mem_ofPred_eq, h_deg, false_and, ite_false,
      sum_const_zero]

/-- For `f` on permutations of `Fin k`, the sum of `f (σ 0 * ⋯ * σ m)` over all families `σ` is
`k ! ^ m` times the sum of `f`: choose `σ 1, …, σ m` and solve for `σ 0`. -/
lemma sum_comp_prod_ofFn (f : Perm (Fin k) → ℝ) :
    ∑ σ : Fin (m + 1) → Perm (Fin k), f (ofFn σ).prod =
      k.factorial ^ m * ∑ τ : Perm (Fin k), f τ := by
  let e : Perm (Fin k) × (Fin m → Perm (Fin k)) ≃ (Fin (m + 1) → Perm (Fin k)) :=
    (prodCongrLeft fun g ↦ .mulRight (ofFn g).prod⁻¹).trans (consEquiv fun _ ↦ Perm (Fin k))
  rw [← e.sum_comp]
  simp [e, sum_prod_type_right, card_perm]

/-- Let `P > 1` and `q = P ^ (m + 1)`. Let `Ω` be a set whose preimage under the step map is the
cone. Then `Ω` fills the fraction `|det (1 - id / q)| / k ! * ∑ τ, sign τ / |det (1 - τ / q)|` of
the volume of the slab `degreeSlab k D` of vectors `β ≥ 0` with `∑ b, β (b, j)` in `[D j - 1, D j]`
for all `j`. -/
lemma volume_real_inter_degreeSlab_eq_signed_sum {v : Fin (m + 1) → Bool} (hP : 1 < P)
    (D : Fin (m + 1) → ℝ) {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    volume.real (Ω ∩ degreeSlab k D) =
      |detOneSubPerm (P ^ (m + 1)) (1 : Perm (Fin k))| / k.factorial *
        (∑ τ : Perm (Fin k), τ.sign / |detOneSubPerm (P ^ (m + 1)) τ|) *
          volume.real (degreeSlab k D) := by
  -- Integrate the pointwise count `sum_indicator_positiveStepSet` over `ν`: each set is a linear
  -- preimage of a part of the slab, and the determinants are known up to a common constant.
  let Δ (τ : Perm (Fin k)) : ℝ := |detOneSubPerm (P ^ (m + 1)) τ|
  show _ = Δ 1 / k.factorial * (∑ τ : Perm (Fin k), τ.sign / Δ τ) * volume.real (degreeSlab k D)
  obtain ⟨c, hc⟩ := exists_det_permStep_eq (k := k) P v hP
  obtain ⟨hc_ne, hΔ_ne⟩ : c ≠ 0 ∧ Δ 1 ≠ 0 := by
    simpa [hc, Δ] using det_permStep_ne_zero (k := k) P v hP 1
  have h_fin (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
      volume (positiveStepSet v P D σ τ Y) ≠ ⊤ := by
    rw [volume_positiveStepSet P v hP]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isBounded_inter_degreeSlab D Y).measure_lt_top.ne
  have h_vol (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
      volume.real (positiveStepSet v P D σ τ Y) =
        (|c| * Δ (ofFn σ).prod)⁻¹ * volume.real (Y ∩ degreeSlab k D) := by
    simp [Measure.real, volume_positiveStepSet P v hP, hc, abs_mul, Δ, abs_nonneg]
  have h_meas_univ (σ : Fin (m + 1) → Perm (Fin k)) :
      MeasurableSet (positiveStepSet v P D σ 1 univ) := by
    simp only [positiveStepSet, measurableSet_setOfPred, Set.mem_Icc, Set.mem_univ]; fun_prop
  have h_meas_Ω (τ : Fin (m + 1) → Perm (Fin k)) :
      MeasurableSet (positiveStepSet v P D 1 τ Ω) := by
    simp only [positiveStepSet, hΩ, pieriCone, mem_ofPred_eq, measurableSet_setOfPred, Set.mem_Icc]
    fun_prop
  have h_int : ∑ τ : Fin (m + 1) → Perm (Fin k), volume.real (positiveStepSet v P D 1 τ Ω) =
      ∑ σ : Fin (m + 1) → Perm (Fin k),
        volume.real (positiveStepSet v P D σ 1 univ) * sign (ofFn σ).prod := by
    have h_count : ∫ ν, ∑ τ, (positiveStepSet v P D 1 τ Ω).indicator (fun _ ↦ (1 : ℝ)) ν =
        ∫ ν, ∑ σ : Fin (m + 1) → Perm (Fin k),
          (positiveStepSet v P D σ 1 univ).indicator (fun _ ↦ (sign (ofFn σ).prod : ℝ)) ν := by
      simp_rw [sum_indicator_positiveStepSet P (zero_le_one.trans hP.le) D hΩ]
    rw [integral_finsetSum, integral_finsetSum] at h_count
    · simpa [h_meas_univ, h_meas_Ω] using h_count
    · exact fun σ _ ↦ (integrableOn_const (h_fin σ 1 univ)).integrable_indicator (h_meas_univ σ)
    · exact fun τ _ ↦ (integrableOn_const (h_fin 1 τ Ω)).integrable_indicator (h_meas_Ω τ)
  have h_eq : (k.factorial : ℝ) ^ (m + 1) * ((|c| * Δ 1)⁻¹ * volume.real (Ω ∩ degreeSlab k D)) =
      k.factorial ^ m * ∑ τ : Perm (Fin k),
        (|c| * Δ τ)⁻¹ * volume.real (degreeSlab k D) * sign τ := by
    simpa [← sum_comp_prod_ofFn, h_vol, card_perm] using h_int
  have h_sum : ∑ τ : Perm (Fin k), (|c| * Δ τ)⁻¹ * volume.real (degreeSlab k D) * sign τ =
      |c|⁻¹ * (∑ τ : Perm (Fin k), τ.sign / Δ τ) * volume.real (degreeSlab k D) := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun τ _ ↦ by ring
  rw [h_sum, pow_succ] at h_eq
  field_simp at h_eq ⊢
  linear_combination h_eq

end SignedCount

section InterlacingCone

open _root_.Finset _root_.Matrix _root_.MeasureTheory _root_.Equiv _root_.LinearMap _root_.ENNReal

/-- The slab of one letter, the nonnegative vectors of `ℝ ^ k` with sum at most `1`, has positive
volume. -/
lemma volume_real_degreeSlab_one_pos (k : ℕ) : 0 < volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
  let a : Fin k × Fin 1 → ℝ := fun _ ↦ (k : ℝ)⁻¹
  have h_box : Set.Icc 0 a ⊆ degreeSlab k (1 : Fin 1 → ℝ) := fun β ⟨h_low, h_up⟩ ↦
    ⟨h_low, fun j ↦ ⟨by simpa using sum_nonneg fun b _ ↦ h_low (b, j),
      (sum_le_sum fun b _ ↦ h_up (b, j)).trans (by simp [a, mul_inv_le_one])⟩⟩
  have h_box_pos : 0 < volume.real (Set.Icc 0 a) :=
    toReal_pos (by simp [a, Real.volume_Icc_pi]) measure_Icc_lt_top.ne
  exact h_box_pos.trans_le (measureReal_mono h_box (isBounded_degreeSlab 1).measure_lt_top.ne)

/-- The case of one letter, the only element of `Fin 1`, with sign `+` (`⊤` is the constant function
`true`). For `q > 1` the cone `pieriCone ⊤ q` of vectors with `q * β (b + 1) ≤ β b` fills the
fraction `∏ b < k, (q - 1) / (q ^ (b + 1) - 1)` of `degreeSlab k 1`, the simplex of vectors `β ≥ 0`
in `ℝ ^ k` with `∑ b, β b` in `[0, 1]`. -/
lemma volume_real_pieriCone_inter_degreeSlab_one (k : ℕ) {q : ℝ} (hq : 1 < q) :
    volume.real (pieriCone ⊤ q ∩ degreeSlab k (1 : Fin 1 → ℝ)) =
      (∏ b : Fin k, (q ^ (b.val + 1) - 1) / (q - 1))⁻¹ *
        volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
  -- The nonnegative part of the cone is an orthant in the coordinates `β b - q β (b + 1)`. Rescaled
  -- by `d b`, they define a triangular map `F` that keeps the degree `∑ b, β b`.
  let d (i : ℕ) : ℝ := (q ^ (i + 1) - 1) / (q - 1)
  have hd_pos (i : ℕ) : 0 < d i := by simp [d, one_lt_pow₀, hq]
  have hd_zero : d 0 = 1 := by simp [d, sub_ne_zero, hq.ne']
  have hd_succ (i : ℕ) : d (i + 1) - 1 = q * d i := by
    simp only [d]; field_simp [sub_ne_zero.2 hq.ne']; ring
  let coord (b : ℕ) : (Fin k × Fin 1 → ℝ) →ₗ[ℝ] ℝ := if h : b < k then .proj (⟨b, h⟩, 0) else 0
  have h_coord (b : Fin k) (β : Fin k × Fin 1 → ℝ) : coord b β = β (b, 0) := by simp [coord]
  let F : Module.End ℝ (Fin k × Fin 1 → ℝ) := pi fun x ↦ d x.1 • (coord x.1 - q • coord (x.1 + 1))
  have hF (β : Fin k × Fin 1 → ℝ) (b : Fin k) :
      F β (b, 0) = d b * (β (b, 0) - q * coord (b + 1) β) := by simp [F, h_coord]
  have h_det : F.det = ∏ b : Fin k, d b := by
    have h_tri : ((toMatrix' F).reindex (prodUnique _ _) (prodUnique _ _)).IsUpperTriangular := by
      intro b b' h_lt
      have h_ne : b.val ≠ b'.val ∧ b.val + 1 ≠ b'.val :=
        ⟨(Fin.lt_def.1 h_lt).ne', (Nat.lt_succ_of_lt (Fin.lt_def.1 h_lt)).ne'⟩
      simp [Fin.ext_iff, F, coord, DFunLike.dite_apply, h_ne]
    rw [← det_toMatrix', ← det_reindex_self (prodUnique _ _), det_of_isUpperTriangular h_tri]
    simp [Fin.ext_iff, F, coord, DFunLike.dite_apply]
  have h_det_pos : 0 < F.det := by simp [prod_pos, h_det, hd_pos]
  have h_deg (β : Fin k × Fin 1 → ℝ) : ∑ b, F β (b, 0) = ∑ b, β (b, 0) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    calc ∑ b : Fin k, (F β (b, 0) - β (b, 0))
        = ∑ b ∈ range k, ((d b - 1) * coord b β - (d (b + 1) - 1) * coord (b + 1) β) := by
          rw [sum_range]
          exact sum_congr rfl fun b _ ↦ by rw [hF, hd_succ, h_coord]; ring
      _ = 0 := by rw [sum_range_sub' fun b ↦ (d b - 1) * coord b β]; simp [hd_zero, coord]
  have h_pre : pieriCone ⊤ q ∩ degreeSlab k 1 = F ⁻¹' degreeSlab k 1 := by
    ext β
    have h_nonneg : 0 ≤ F β ↔ ∀ b : Fin k, q * coord (b + 1) β ≤ β (b, 0) := by
      simp [Pi.le_def, hF, hd_pos]
    suffices h_orthant :
        (∀ b b' : Fin k, b.val + 1 = b' → q * β (b', 0) ≤ β (b, 0)) ∧ 0 ≤ β ↔ 0 ≤ F β by
      simp [pieriCone, degreeSlab, h_deg, ← and_assoc, ← h_orthant]
    rw [h_nonneg]
    refine ⟨fun ⟨h_step, hβ⟩ b ↦ ?_, fun h_step ↦
      ⟨fun b b' h_succ ↦ by simpa [h_succ, h_coord] using h_step b, fun ⟨b, j⟩ ↦ ?_⟩⟩
    · by_cases hb : b.val + 1 < k
      · simpa [coord, hb] using h_step b ⟨b + 1, hb⟩ rfl
      · simpa [coord, hb] using hβ (b, 0)
    · -- `0 ≤ β b` for the last `b`; descend to all `b`.
      obtain rfl : j = 0 := Subsingleton.elim j 0
      induction b using WellFoundedGT.induction with
      | ind b ih =>
        refine (mul_nonneg (zero_le_one.trans hq.le) ?_).trans (h_step b)
        by_cases hb : b.val + 1 < k
        · simpa [coord, hb] using ih ⟨b + 1, hb⟩ (Nat.lt_succ_self b)
        · simp [coord, hb]
  rw [h_pre, Measure.real, volume.addHaar_preimage_linearMap h_det_pos.ne', toReal_mul,
    toReal_ofReal (abs_nonneg _), abs_inv, abs_of_pos h_det_pos, h_det, Measure.real]

/-- Volume of the image of the cone in a slab. Let `P > 1` and `q = P ^ N`, and let `Ω` be a set
whose preimage under the step map is the cone. Then the volume of `Ω ∩ degreeSlab k D`, multiplied
by `∏ l < k, (q ^ (l + 1) - 1) / (q - 1)`, equals the volume of the slab. -/
theorem prod_mul_volume_real_inter_degreeSlab {k N : ℕ} [NeZero N] {v : ZMod N → Bool} {P : ℝ}
    (hP : 1 < P) (D : ZMod N → ℝ) {Ω : Set (Fin k × ZMod N → ℝ)}
    (hΩ : ∀ ν : Fin k × ZMod N → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    (∏ l : Fin k, ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1)) * volume.real (Ω ∩ degreeSlab k D) =
      volume.real (degreeSlab k D) := by
  -- By `volume_real_inter_degreeSlab_eq_signed_sum` the share `c` of `Ω` in the slab depends only
  -- on `k` and `q = P ^ N`. So it can be computed for one letter with the sign `+` and `q` in place
  -- of `P`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  set q : ℝ := P ^ (m + 1)
  have hq : 1 < q := one_lt_pow₀ hP m.succ_ne_zero
  let c : ℝ := |detOneSubPerm q (1 : Perm (Fin k))| / k.factorial *
    ∑ τ : Perm (Fin k), τ.sign / |detOneSubPerm q τ|
  -- `ZMod (m + 1)` is `Fin (m + 1)` by definition.
  have h_share : volume.real (Ω ∩ degreeSlab k D) = c * volume.real (degreeSlab k D) :=
    volume_real_inter_degreeSlab_eq_signed_sum P hP D hΩ
  have h_block : volume.real (pieriCone ⊤ q ∩ degreeSlab k (1 : Fin 1 → ℝ)) =
      c * volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
    -- For one letter the step map is the homothety of ratio `q - 1 > 0`.
    have h_cone (ν : Fin k × Fin 1 → ℝ) :
        permStep ⊤ q 1 ν ∈ pieriCone ⊤ q ↔ ν ∈ pieriCone ⊤ q := by
      have h_pos : 0 < q - 1 := sub_pos.2 hq
      simp [pieriCone, field]
    simpa only [zero_add, pow_one] using volume_real_inter_degreeSlab_eq_signed_sum (m := 0) q hq 1
      h_cone
  have hc : (∏ l : Fin k, (q ^ (l.val + 1) - 1) / (q - 1))⁻¹ = c :=
    mul_right_cancel₀ (volume_real_degreeSlab_one_pos k).ne'
      ((volume_real_pieriCone_inter_degreeSlab_one k hq).symm.trans h_block)
  rw [h_share, ← hc, mul_inv_cancel_left₀ (prod_pos fun l _ ↦ by simp [one_lt_pow₀, hq]).ne']

end InterlacingCone

end New
end GRHReadable
end


