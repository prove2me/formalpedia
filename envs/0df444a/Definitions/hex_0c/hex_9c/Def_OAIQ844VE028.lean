-- Prove2me | Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
-- name    : OAIQ844VE028
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:51:01.204942+00:00
-- url     : https://prove2.me/theorems/0c9cd85e-dc2e-5eef-976e-ce8554ce7066
-- title:
--   Definitions bundle OAIQ844VE028 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 600 declarations of OpenAI's Lean: 281 definitions, 4 inductive types or structures, 15 instances and 300 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Extraction.join`, `OAI.NumberTheory.EffectiveVojta.Extraction.noSlots`, `OAI.NumberTheory.EffectiveVojta.Extraction.slot`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock.num`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Lawful`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Link`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Witnesses`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.child`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.congrTest`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.game`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.ground`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.interp`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.laws`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.refuter`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.slot`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.tableOf`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Valid`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_154`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_170` and 245 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_AffinePatchCover`, `EffectiveVojta_Algorithm_ViolationTest`, `EffectiveVojta_ContactCode_Exclusions`, `EffectiveVojta_Extraction_Dictionary`, `EffectiveVojta_HerbrandSearch_BooleanTests`, `EffectiveVojta_HerbrandSearch_Completeness`, `EffectiveVojta_HerbrandSearch_Language`, `EffectiveVojta_HerbrandSearch_Soundness`, `EffectiveVojta_HerbrandSearch_Validity`, `EffectiveVojta_HomogeneousContactTest`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_GaussianElimination`, `EffectiveVojta_Jacobian_LabelBounds`, `EffectiveVojta_ManySortedModel_Dictionary`, `EffectiveVojta_ManySortedModel_TheoryExtension`, `EffectiveVojta_PresentingProjectiveMaps`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Search`, `Transcendence_Eff_Basic`, `Transcendence_Eff_Core`, `Transcendence_Eff_Data`, `Transcendence_Eff_DataOps`, `Transcendence_Eff_ModuleDefs`, `Transcendence_Eff_Program`, `Transcendence_Eff_QuotDefs`, `Transcendence_Eff_RingEquiv`, `Transcendence_Eff_Steps`, `Vojta_FixedRank_Statements`, `Vojta_Geometry_Counting_ContactIndicator`, `Vojta_Geometry_JetCounting_MonomialCosts`, `Vojta_Geometry_Scheme_Separated`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000`, `OAIQ844VE002`, `OAIQ844VE003`, `OAIQ844VE006`, `OAIQ844VE007` and `OAIQ844VE008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE054`, `OAIQ844VE055`, `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`; the statements `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_num_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_setBit_s844`, `OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_subtype_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enumerate_s844`, `OAI.NumberTheory.Transcendence.Effective.can_fst_s844`, `OAI.NumberTheory.Transcendence.Effective.can_option_eq_s844`, `OAI.NumberTheory.Transcendence.Effective.can_semi_exists_s844`, `OAI.NumberTheory.Transcendence.Effective.can_semi_exists_uniform_s844`, `OAI.NumberTheory.Transcendence.Effective.can_semi_of_decide_s844`, `OAI.NumberTheory.Transcendence.Effective.can_semi_test_nat_s844`, `OAI.NumberTheory.Transcendence.Effective.can_snd_s844` and `OAI.NumberTheory.Transcendence.Effective.eff_nat_unpair_s844`; the proofs of `OAI.NumberTheory.Transcendence.Effective.can_fst_s844`, `OAI.NumberTheory.Transcendence.Effective.can_nat_find_partial_s844` and `OAI.NumberTheory.Transcendence.Effective.can_snd_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePatchCover
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine patches, covers and pullback coordinates
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}}

namespace Patch

variable {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma eval_ev [Algebra R A] {x : X.pt A} (hx : π.pt x = Sp.pt (algebraMap R A))
    (p : MvPolynomial (Fin P.n) R) :
    x.eval (P.eval p) = MvPolynomial.aeval (P.ev x) p := by
  rw [P.chart.eval_ev, hx, Sp.toRingHom_pt]
  rfl

lemma coord_map {x : X.pt A} (hx : x.support ∈ P.U) (f : A →+* B) :
    P.coord (x.map f) = (P.coord x).map f := by
  rw [coord, coord, List.map_ofFn]
  exact congrArg List.ofFn (funext (P.chart.ev_map_of_mem hx f))

end Patch

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Statements
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical bundles and section values for effective bounded-degree inequalities

The exterior rank here equals the Krull dimension. The fibre of a module at
a point over a ring is the space of global sections of its pullback.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical

namespace OAI.NumberTheory.Vojta.FixedRank

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- For smooth proper integral varieties (in char zero). -/
structure LogFacts (π : X ⟶ sp k) : Prop where
  snc (D : X.IdealSheafData) : HasSimpleNormalCrossings D → HasNormalCrossings D
  empty : HasSimpleNormalCrossings (vanishing (X := X) ∅)
  empty_log (L : X.Modules) (h : Canonical π L) :
    Nonempty (logCanonicalBundle π (vanishing ∅) ≅ L)
  divisor (D : X.IdealSheafData) : HasNormalCrossings D →
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X)
  geometric (D : X.IdealSheafData) : HasNormalCrossings D ↔ HasNormalCrossings (D.comap (proj π))
  canonical (D : X.IdealSheafData) (hD : HasNormalCrossings D) :
    IsLine (logCanonicalBundle π D) ∧
    ∀ L, IsLogCanonicalBundle π D L ↔ Nonempty (logCanonicalBundle π D ≅ L)

/-- For proper integral X in characteristic zero. -/
structure VarietyFacts (π : X ⟶ sp k) : Prop where
  dim : ∃ d : ℕ, topologicalKrullDim X = d
  finite (L : X.Modules) (h : IsLine L) :
    letI := globals π L
    FiniteDimensional k Γ(L, ⊤)
  positivity (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    (Big π L ↔ Big π M) ∧ (Ample L ↔ Ample M)
  log : Smooth π → LogFacts π

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_ViolationTest
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Violations of the height inequality

The predicate `Bad` compares real heights and contact costs over a number field.
It uses an absolute degree bound and the discriminant of that field. The proof
search needs no decision procedure for the real inequality.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

instance instNonemptyWorld : Nonempty World :=
  ⟨{ F := ℚ, β := 0, xs := [], slack := 0 }⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repFin _root_.OAI.NumberTheory.Transcendence.Effective.repList _root_.OAI.NumberTheory.Transcendence.Effective.repSigma
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectiveness via lazy realizability

Logic for working with algorithms: partial recursive functions on naturals,
on arbitrary (promised) domains and up to possibly many-valued specifications.
Supports higher-order functions, dependent types, quotients, data that have many
codes, etc. No choice of low-level encoding has to propagate beyond a
corresponding I/O lemma.

## Reading statements

* `ETask` is an algorithmic task; `Can A` means solvable.
* `A ⟶ₑ B`: reduce B to A, i.e. compute B given A. `A ∧ₑ B`: do both.
* `ALL x, A x`: single solution that works for all x. Does NOT give the
  algorithm a code for x! `SOME x, A x`: solve the task for some x.
* `getE x`: produce x, relative to a representation (`ERep`, typically
  inferred). `INPUT x, A x` is `ALL x, getE x ⟶ₑ A x`.
* `FIND x, p x`: produce some x satisfying p.
* `Eff x` is `Can (getE x)`, computability. For functions: computes outputs
  from inputs (uniformly). You can use proofs as inputs (domain promises),
  Prop as output (DECIDES a predicate; for r.e., use `semi`), even return
  an `ETask` (in which case read 'produce' as 'solve').

E.g., `Eff (fun (x : ℕ) (_ : Good x) => FIND y : ℕ, Spec x y)` means existence of
a partial recursive function on ℕ which on each good x returns some satisfactory y.

As usual with computability statements, take care which parameters the algorithm
must be uniform in; e.g., `∀ x : ℕ, Eff (f x)` for `f : ℕ → ℕ` is vacuous;
use `Eff f` or `Can (INPUT x, getE (f x))`.

## Semantics

A task specifies a success criterion on a *computation*, a `Part ℕ`. In
particular solving a task needn't involve halting, unless the specification
calls for it. Application inputs are provided as program numbers (to allow
laziness, dovetailing etc.; it is not required that the algorithm preserve
extensional equality).

`ALL`, `SOME` and `INPUT` support either unparenthesized arguments (possibly with
a common type), or parenthesized arguments and instance binders.
Like ∃ binder syntax, the type in a binder group is *duplicated*: avoid capture
(e.g. don't write `(x y : T x)`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Nat.Partrec (Code)
universe u v
variable {α : Sort u}

/-! ### Operational semantics -/

/-! ### Tasks -/

section

/-- Semidecision problem: halt iff p. -/
def semi (p : Prop) : ETask :=
  ⟨fun r => r.Dom ↔ p⟩

instance repTask : ERep ETask := ⟨fun A => A⟩

end

open Lean


end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Data
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard representations and tasks

Products and dependent pairs componentwise; subtypes via ambient;
lists via length and indexed access.

`enumerate α` asks for a description of a type as effectively enumerable.
It supports semidecidable existential quantification and search.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v
variable {α : Type u} {β : Type v}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance repProd [ERep α] [ERep β] : ERep (α × β) :=
  ⟨fun p => (OAI.NumberTheory.Transcendence.Effective.getE (Prod.fst p) ∧ₑ OAI.NumberTheory.Transcendence.Effective.getE (Prod.snd p))⟩

instance repSubtype [ERep α] {p : α → Prop} : ERep (Subtype p) :=
  .via Subtype.val

instance repBool : ERep Bool := .via Bool.toNat

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance repOption [ERep α] : ERep (Option α) :=
  ⟨fun o => (OAI.NumberTheory.Transcendence.Effective.getE (Option.isSome o) ∧ₑ OAI.NumberTheory.Transcendence.Effective.eAll fun (h : Option.isSome o = Bool.true) => OAI.NumberTheory.Transcendence.Effective.getE (Option.get o h))⟩

instance repSum [ERep α] [ERep β] : ERep (α ⊕ β) :=
  .via fun s => (s.getLeft?, s.getRight?)

instance repInt : ERep ℤ := .via (fun z => (z.toNat, (-z).toNat))

instance repRat : ERep Rat := .via fun q => (q.num, q.den)

instance repMultiset [ERep α] : ERep (Multiset α) :=
  .image (fun l : List α => (l : Multiset α))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Give an enumeration of α, allowing blanks (with emptiness of each slot
decidable). Each nonblank slot names one or more elements of α; the same
representation has to work for all elements named there. -/
def enumerate (γ : Sort u) [ERep γ] : ETask :=
  (OAI.NumberTheory.Transcendence.Effective.eSome.{max 1 u} fun (p : ℕ → γ → Prop) => OAI.NumberTheory.Transcendence.Effective.ensureE (∀ (x : γ), ∃ (n : ℕ), p n x) ((OAI.NumberTheory.Transcendence.Effective.getE (α := ℕ → Prop) fun (n : ℕ) => ∃ (x : γ), p n x) ∧ₑ OAI.NumberTheory.Transcendence.Effective.eInput fun (n : ℕ) => OAI.NumberTheory.Transcendence.Effective.eAll fun (x : γ) => OAI.NumberTheory.Transcendence.Effective.eAll fun (x_1 : p n x) => OAI.NumberTheory.Transcendence.Effective.getE x))

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_QuotDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Representations for maps, submodules, quotients and localizations

`ERep` for a `Submodule` is via a list of generators (so in particular only
fg submodules can be represented). Operations on quotient modules or rings
typically do not require this data.

`ERep` for a `RingHom` is via the underlying function. This does not in
itself provide any effective control of finite presentations; when working
with a finitely presented ring extension we may also need a list of generators
and relations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S M : Type*}

instance repRingHom [NonAssocSemiring R] [NonAssocSemiring S] [ERep R] [ERep S] :
    ERep (R →+* S) := .via fun f => ⇑f

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Program
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Program synthesis kernel

A small set of rules for the eff tactics.

A judgment `Runs s e A` says program e solves task A at environment s.
Usually e is a metavariable in a smaller context (for uniformity).

Internally we use unwrapped proofs, i.e. `Solves A (e.run s)`. Unwrapped
proofs for functions can be applied by simple argument application (without
repeating the task), thanks to definitional equalities for the operational
semantics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Nat.Partrec (Code)
open Encodable

universe u v

/-! ### Computability preliminaries -/

variable {α : Type u} [Primcodable α]

/-! ### Programs -/

namespace EProg

theorem run_constNat (n : ℕ) (s : EEnv) : (constNat n).run s = Part.some n := by exact rfl

end EProg

/-! ### Rules -/

open EProg

theorem Can.solves {A} (h : Can A) (s : EEnv) :
    Solves A (h.prog.run s) := Classical.choose_spec h

theorem solveNum (s : EEnv) (n : ℕ) :
    Solves (getE n) ((constNat n).run s) := run_constNat ..

/-! ### Recursion -/


/-! ### I/O -/

/-- An argument evaluating to n, chosen computably. -/
def natArg (n : ℕ) : EArg :=
  ⟨closureCode (Computable.fst (α := ℕ) (β := ℕ)).partrec.to₂ n,
   Part.some n,
   closureCode_spec _ n 0⟩

theorem computable_natArg : Computable (fun n => (natArg n).num) :=
  computable_closureCode (Computable.fst (α := ℕ) (β := ℕ)).partrec.to₂

theorem natArg_out (n : ℕ) : (natArg n).out = Part.some n := by exact rfl

/-- Feed a natural to a procedure. -/
def feedNat (f : Part ℕ) (n : ℕ) : Part ℕ := callE f (natArg n).num

theorem partrec_feedNat {f : α → Part ℕ} (hf : Partrec f)
    {g : α → ℕ} (hg : Computable g) :
    Partrec (fun x => feedNat (f x) (g x)) :=
  partrec_callE hf (computable_natArg.comp hg)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem solves_feedNat {r : Part ℕ} {n : ℕ} {A : ETask}
    (h : Solves ((OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) A)) r) : Solves A (feedNat r n) :=
  h (natArg n) (natArg_out n)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Output a procedure implementing f (at parameter x) on a Nat input. -/
theorem closeNat {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ c : α → Part ℕ, Partrec c ∧
      ∀ x n (A : ETask), Solves A (f x n) → Solves ((OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) A)) (c x) := by
  have h : Partrec₂ (fun x i => (ueval i 0).bind (f x)) :=
    ((partrec_ueval.comp .snd (.const 0)).bind
      (hf.comp (Computable.fst.comp .fst) .snd).to₂).to₂
  obtain ⟨g, hg, he⟩ := closure_exists h
  refine ⟨fun x => Part.some (g x), hg, ?_⟩
  intro x n A hx arg ha
  rw [callE_some, he, arg.spec, show arg.out = Part.some n from ha]
  simpa

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_nat_iff {A : ℕ → ETask} :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ A n)) ↔ ∃ f : ℕ → Part ℕ, Partrec f ∧ ∀ n, Solves (A n) (f n) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨feedNat r, partrec_feedNat (.const' r) .id, fun n => solves_feedNat (hr n)⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, _, hc⟩ := closeNat (hf.comp (Computable.snd (α := ℕ))).to₂
    exact ⟨c 0, fun n => hc 0 n _ (h n)⟩


theorem eff_nat₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) : Eff f := by
  obtain ⟨c, hc, h⟩ := closeNat hf.partrec₂
  exact can_nat_iff.mpr ⟨c, hc, fun x y => h x y _ rfl⟩

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Steps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repBool _root_.OAI.NumberTheory.Transcendence.Effective.repFin _root_.OAI.NumberTheory.Transcendence.Effective.repInt _root_.OAI.NumberTheory.Transcendence.Effective.repList _root_.OAI.NumberTheory.Transcendence.Effective.repMultiset _root_.OAI.NumberTheory.Transcendence.Effective.repOption _root_.OAI.NumberTheory.Transcendence.Effective.repProd _root_.OAI.NumberTheory.Transcendence.Effective.repRat _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom _root_.OAI.NumberTheory.Transcendence.Effective.repSigma _root_.OAI.NumberTheory.Transcendence.Effective.repSubtype _root_.OAI.NumberTheory.Transcendence.Effective.repSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The eff tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `Solves A (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

/-! ### Builder lemmas -/

open EProg

universe u

theorem firstEv (s : EEnv) (e : EProg) (A B : ETask)
    (h : Solves (A ∧ₑ B) (e.run s)) : Solves A (e.first.run s) :=
  h.1

theorem secondEv (s : EEnv) (e : EProg) (A B : ETask)
    (h : Solves (A ∧ₑ B) (e.run s)) : Solves B (e.second.run s) :=
  h.2


theorem abortEv (s : EEnv) (A : ETask) (h : False) : Solves A (dummy.run s) :=
  h.elim

/-! ### Expression builders -/

open Lean Meta


end OAI.NumberTheory.Transcendence.Effective.Tactic

/-! # Individual steps for eff manual proofs -/


namespace OAI.NumberTheory.Transcendence.Effective.Tactic

universe u

theorem viaVal (s : EEnv) (e : EProg) (α : Sort u) [ERep α] (x y : α)
    (h : Runs s e (getE y)) (eq : y = x) : Runs s e (getE x) :=
  eq ▸ h

open Lean Meta Elab Lean.Elab.Tactic


end OAI.NumberTheory.Transcendence.Effective.Tactic
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_RingEquiv
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ring equivalences

Represent both directions. Also includes some rules for `CommRingCat`
(for isomorphisms, see `OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Category`, where we
only represent the forward arrow).
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance repRingEquiv {R : Type u} {S : Type v} [Mul R] [Add R] [Mul S] [Add S] [ERep R] [ERep S] :
    ERep (R ≃+* S) :=
  ⟨fun e => (OAI.NumberTheory.Transcendence.Effective.getE (α := R → S) (DFunLike.coe (β := fun (x : R) => S) e) ∧ₑ OAI.NumberTheory.Transcendence.Effective.getE (α := S → R) (DFunLike.coe (β := fun (x : S) => R) (RingEquiv.symm e)))⟩

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

section

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/

namespace OAI.NumberTheory.Transcendence.Effective


universe u v

/-!
# Recursion

Use
```
eff_rec ih on x y z => m
```
to introduce binders (as `eff_intro`), and get induction hypothesis
`ih` for the same task with the condition that the measure m is smaller.
This condition goes after the specified binders (as an ALL).

* Measure can refer to variables for ALL and INPUT binders (not arrows).
* Give distinct names (context can be reordered by subst).
* Measure should have a type with a well-founded <. Or specify your own
  well-founded relation by adding `using ...` after m (give well-foundedness
  proof). The type and relation are fixed, not dependent on the binders.
* Set `pp.funBinderTypes` to see the condition binder in the pretty printer.
* Often useful to combine with `eff_destruct`.

Ultimately this rests on Kleene's recursion theorem.
-/

namespace Tactic
namespace Rec

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem meas_at (ι : Sort u) (A : ETask) (x : ι) :
    Measured ι A (fun p => (@OAI.NumberTheory.Transcendence.Effective.eAll (p x) fun (x : p x) ↦ A)) where
  collect h := h x rfl
  restrict _ h hx := h x hx rfl


set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem meas_all (ι : Sort u) (α : Sort v) (A : α → ETask) (B : α → (ι → Prop) → ETask)
    (h : ∀ x, Measured ι (A x) (B x)) :
    Measured ι (eAll A) (fun p => (@OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ B x p)) where
  collect f x := (h x).collect fun i => f i x
  restrict p f x := (h x).restrict p fun i hi => f i hi x

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem meas_arrow (ι : Sort u) (D A : ETask) (B : (ι → Prop) → ETask)
    (h : Measured ι A B) :
    Measured ι ((OAI.NumberTheory.Transcendence.Effective.eArrow D A)) (fun p => (OAI.NumberTheory.Transcendence.Effective.eArrow D (B p))) where
  collect f x hx := h.collect fun i => f i x hx
  restrict p f x hx := h.restrict p fun i hi => f i hi x hx

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem meas_input (ι : Sort u) (α : Sort v) [ERep α] (A : α → ETask)
    (B : α → (ι → Prop) → ETask) (h : ∀ x, Measured ι (A x) (B x)) :
    Measured ι (eInput A) (fun p => (OAI.NumberTheory.Transcendence.Effective.eInput fun (x : α) => B x p)) :=
  meas_all ι α _ (fun x p => (OAI.NumberTheory.Transcendence.Effective.getE x ⟶ₑ B x p))
    fun x => meas_arrow ι _ _ _ (h x)

open Lean Meta Elab Lean.Elab.Tactic

end Rec
end Tactic

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic


end Tactic

/-! ### Option -/

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

theorem eff_nat_add : Eff (fun x y : ℕ => x + y) :=
  eff_nat₂ Primrec.nat_add.to_comp

theorem eff_nat_sub : Eff (fun x y : ℕ => x - y) :=
  eff_nat₂ Primrec.nat_sub.to_comp

theorem eff_nat_pair : Eff Nat.pair :=
  eff_nat₂ (Computable.encode (α := ℕ × ℕ))

/-! ### Fin -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_ModuleDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective modules

* `moduleOps` concerns operations on the module; not the scalars.
* `basisData` produces a finite basis with both the vectors and the
  coordinate decomposition map effective.
* `vectorData` for vector spaces: both of these, plus deciding equality.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

open Module

noncomputable section

universe u v w

instance repAddHom {M : Type u} {N : Type v} [AddZeroClass M] [AddZeroClass N]
    [ERep M] [ERep N] : ERep (M →+ N) :=
  .via fun f => ⇑f

instance repAddEquiv {M : Type u} {N : Type v} [Add M] [Add N] [ERep M] [ERep N] :
    ERep (M ≃+ N) :=
  .via fun f => (⇑f, ⇑f.symm)

section

variable {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] [ERep M] [ERep N]
    (σ : R →+* S) {τ : S →+* R}

instance repLinearMap : ERep (M →ₛₗ[σ] N) :=
  .via fun f => ⇑f

end

end
end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactCode_Exclusions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excluding finite places

A list containing a nonzero element of each excluded prime ideal suffices
to skip all the excluded places. One can use ideal generators or the
underlying rational primes. The test may also skip other places.
-/

section

open OAI.NumberTheory.Transcendence.Arith IsLocalRing

namespace OAI.NumberTheory.EffectiveVojta.ContactCode

variable {k : Type} [Field k] {F : Type} [Field F] {R : ValuationSubring F}

theorem unit_val {a : R} : Unit (· ∈ R) (a : F) ↔ IsUnit a := by
  constructor
  · rintro ⟨hne, _, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  · intro h
    refine ⟨(h.map R.subtype).ne_zero, a.property, ?_⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have e : (a : F) * b = 1 := congrArg Subtype.val hb
    rw [inv_eq_of_mul_eq_one_right e]
    exact b.property

theorem maximal_val {a : R} : Maximal (· ∈ R) (a : F) ↔ ¬ IsUnit a := by
  rw [Maximal, unit_val, and_iff_right a.property]

theorem maximal_residue {a : R} : Maximal (· ∈ R) (a : F) ↔ residue R a = 0 := by
  rw [maximal_val, residue_eq_zero_iff]
  rfl

open scoped NumberField

end OAI.NumberTheory.EffectiveVojta.ContactCode
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Language
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-sorted search language

The language has constants, unary and binary function symbols and a unary
predicate. De Bruijn indices represent variables. A loose variable defaults
to the first constant.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

/-- Terms standing in for zero and successor in a validity problem. -/
structure Clock where
  z : Tm
  tick : Tm

def Clock.num (c : Clock) (w : World) : ℕ → w.D
  | 0 => c.z.eval w []
  | n + 1 => c.tick.eval w [c.num w n]

/-- Does the closed formula imply the query, with the specified pair
of numeral parameters? -/
def Valid (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) : Prop :=
  ∀ w : World, φ.eval w [] → ψ.eval w [c.num w p.1, c.num w p.2]

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_TheoryExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer over a finite first-order theory

`Event P` records a proof using finitely many assumptions transferred across
all contexts. It packages the theory as one formula in the one-sorted syntax.
The construction of an event must be exposed to project its formula.

Each one-sorted structure gives a many-sorted reduct. The converse construction
for standard models requires checking symbol agreement on a finite support.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel
open HerbrandSearch

universe u

/-! ## From any raw model to a many-sorted model

Sorts are encoded in the raw model via unary symbols ("normalization"),
`un` with index the sort key. Elements of the sort are the range of its
normalization function. Thus, interpreting the entire many-sorted language
requires no structural conditions whatsoever on the raw model.
-/

/-! ## From a standard context to a raw model -/

variable {C : Type u}

def Label.key : Label C → ℕ
  | .sort A => 2 * A.key
  | .sym A t _ => 2 * Nat.pair A.key t.key + 1

/-! ## Events -/

variable {P Q : ManySortedModel C → Prop}

def saturated (C : Type u) : Event (fun M : ManySortedModel C => M.Saturated) where
  toEv := Ev.top _
  good _ hs _ := hs

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch

noncomputable section

universe u

variable {C : Type u} (dict : ℕ → Label C) (c : C)

/-- A dictionary can be supplied for the trail, agreeing on that trace. -/
@[expose] def Traceable (trail : (Label C → Label C) → Trace C) : Prop :=
  ∃ dict : ℕ → Label C, trail (dict ∘ Label.key) = trail id

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Extraction_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing a dictionary of symbol labels

Given a goal `ManySortedModel.Traceable trail`, `agree_dict` collects labels
from `trail id`, builds the lookup function and proves agreement by
reflexivity. It visits shared subexpressions once.
-/

namespace OAI.NumberTheory.EffectiveVojta.Extraction

open ManySortedModel

universe u

variable {C : Type u}

/-! ## Helpers used in assembled terms -/

@[expose] def noSlots : ℕ → Label C :=
  fun _ => .sort .prop

@[expose] def slot (l : Label C) : ℕ → Label C :=
  fun _ => l

@[expose] noncomputable def join (pivot : ℕ) (left right : ℕ → Label C) :
    ℕ → Label C :=
  fun n => Bool.rec (motive := fun _ => ℕ → Label C) right left (Nat.ble n pivot) n

/-! ## The tactic -/


end OAI.NumberTheory.EffectiveVojta.Extraction
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Validity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Herbrand validity test

At each finite cutoff instantiate universal formulas, introduce fresh symbols
for existential witnesses and impose finitely many equality and congruence laws.
The test enumerates Boolean tables on the resulting finite support and succeeds
if no table satisfies the countermodel constraints.

The bit lengths of the codes alone can grow exponentially with nesting depth.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch
namespace Herbrand

/-! ## Finite boolean constraints -/

/-! ## A world of ground terms

Use all natural numbers as names. Some name explicitly constructed terms,
including witness terms with the position of the existential in the
problem formula tree. Other numbers can just be treated as variables.
-/

/-- Dummy predicate; this world is used only for computations on terms. -/
abbrev ground : World where
  D := ℕ
  con k := term [0, k] []
  un k x := term [1, k] [x]
  bin k x y := term [2, k] [x, y]
  truth _ := True

/-! ## Herbrand tests -/

/-- `b` signals whether seeking satisfaction or refutation. Paths are
stored reversed (outermost node last). -/
def game (n : ℕ) (φ : Fm) (b : Bool) (path e : List ℕ) : Test :=
  match φ with
  | .eq t u => .lit b (t.eval ground e, some (u.eval ground e))
  | .truth t => .lit b (t.eval ground e, none)
  | .neg ψ => game n ψ (!b) (0 :: path) e
  | .conj ψ χ =>
    let p := game n ψ b (0 :: path) e
    let q := game n χ b (1 :: path) e
    if b then p.and q else p.or q
  | .all ψ =>
    if b then Test.meet n (fun x => game n ψ b (0 :: path) (x :: e))
    else game n ψ b (0 :: path) (witness path e :: e)

local infixr:35 " ⋏ₜ " => Test.and
local infixr:25 " ⇒ₜ " => Test.imp

/-- Reflexivity, symmetry, transitivity and compatibility with symbols. -/
def laws (k x y z w : ℕ) : Test :=
  eqTest x x ⋏ₜ
  (eqTest x y ⇒ₜ eqTest y x) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest y z ⇒ₜ eqTest x z) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest (ground.un k x) (ground.un k y)) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest z w ⇒ₜ eqTest (ground.bin k x z) (ground.bin k y w)) ⋏ₜ
  (eqTest x y ⇒ₜ truthTest x ⇒ₜ truthTest y)

def congrTest (n : ℕ) : Test :=
  .meet n fun k => .meet n fun x => .meet n fun y => .meet n fun z =>
    .meet n fun w => laws k x y z w

/-- Goal: countermodel to `φ → ψ` (with the specified parameters). -/
def goal (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Test :=
  congrTest n ⋏ₜ
  game n φ true [0] [] ⋏ₜ
  game n ψ false [1] [c.num ground p.1, c.num ground p.2]

end Herbrand

/-- Stage `n` of the search. Returns true only for validity; for validity
it returns true at some stage. -/
def check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Bool :=
  !(Herbrand.goal c φ ψ p n).feasible

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_BooleanTests
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean constraints on ground terms
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

/-! ## Compatible valuation -/

structure Link (v : Table) (w : World) (g : ℕ → w.D) : Prop where
  con (k) : g (ground.con k) = w.con k
  un (k x) : g (ground.un k x) = w.un k (g x)
  bin (k x y) : g (ground.bin k x y) = w.bin k (g x) (g y)
  eq (x y) : EqR v x y ↔ g x = g y
  truth (x) : TruthR v x ↔ w.truth (g x)

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Completeness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completeness of the validity test

Feasible tables at every stage yield an ultralimit table. Its quotient of
ground terms gives a countermodel. Existential witness terms are independent
of the stage, and each fixed universal instance eventually occurs.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Tables obeying the congruence laws give models -/

def Lawful (v : Table) : Prop :=
  ∀ k x y z w, (laws k x y z w).eval v = true

/-! ## Limit table -/

open Filter

/-! ## Game to truth -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Soundness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of the validity test

Interpreting the witness terms in a countermodel gives a feasible table at
every stage.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Extending an interpretation to ground terms -/

/-! ## Witness interpretations -/

def child : ℕ → Fm → Fm
  | _, .neg φ => φ
  | _, .all φ => φ
  | i, .conj φ ψ => if i = 0 then φ else ψ
  | _, φ => φ

/-- Formula at an address in the parse tree, for looking up each witness. -/
def slot (root : Fm) : List ℕ → Fm
  | [] => root
  | i :: path => child i (slot root path)

open Classical in
noncomputable def refuter (w : World) (φ : Fm) (e : List w.D) : w.D :=
  if h : ∃ x : w.D, ¬ φ.eval w (x :: e) then h.choose else w.con 0

noncomputable def interp (w : World) (root : Fm) : List ℕ → List w.D → w.D
  | [0, k], _ => w.con k
  | [1, k], [x] => w.un k x
  | [2, k], [x, y] => w.bin k x y
  | 3 :: path, e => refuter w (child 0 (slot root path)) e
  | _, _ => w.con 0

open Classical in
noncomputable def tableOf (w : World) (g : ℕ → w.D) : Table
  | (x, some y) => decide (g x = g y)
  | (x, none) => decide (w.truth (g x))

def Witnesses (root : Fm) (w : World) (g : ℕ → w.D) : Prop :=
  ∀ {path e φ}, slot root path = .all φ →
    g (witness path e) = refuter w φ (e.map g)

/-! ## Winning the game in a linking table -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousContactTest
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of the homogeneous contact test

At a nonexcluded place the test uses primitive coordinates. For an
equation with nonzero value there, it also requires a unit value at
some integral coordinates. This forces the primitive scaling factor
to be integral, so the scaled equation still vanishes after reduction.

When the base field maps to the valuation ring, the guards pass
automatically. Specialization into the divisor gives vanishing after
reduction, and a point over the base field where a nonzero polynomial
does not vanish supplies the unit witness.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open ContactCode OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] {n : ℕ} {α : K} {b : Poly}

lemma integral (R : ValuationSubring F) (u : Fin n → R) :
    Integral (· ∈ R) (List.ofFn (R.subtype ∘ u)) := by
  intro _ ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact (u i).property

open IsLocalRing

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GaussianElimination
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row operations and invariants in bounded Gaussian elimination

We use the transvections formalized by Sébastien Gouëzel in Mathlib.
Starting from a nonsingular matrix on a finite index set, we propagate
an invariant along a bounded sequence of row operations. The index set
needs no ordering. Each coefficient comes from the current matrix or
from a fixed constant.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

variable {s : Finset ι} {A : Matrix ι ι K} {i j : ι}

-- If we are cleaning column i next, a nonzero determinant term uses
-- some non-cleaned row j there.
lemma Clean.pivot (h : Clean s A) (hA : A.det ≠ 0) (hi : i ∉ s) :
    ∃ j ∉ s, A j i ≠ 0 := by
  rw [det_apply'] at hA
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hπ
  refine ⟨π i, fun hmem => ?_, hπ.2 i (Finset.mem_univ _)⟩
  have hne : π (π i) ≠ π i := fun he => hi (π.injective he ▸ hmem)
  exact hπ.2 (π i) (Finset.mem_univ _) ((h _ hmem _).trans (ite_eq_right hne))

lemma Clean.add (h : Clean s A) (hj : j ∉ s) (i : ι) (x : K) :
    Clean s (transvection i j x * A) := by
  intro b hb a
  have hne : j ≠ b := fun he => hj (he.symm ▸ hb)
  by_cases ha : a = i
  · rw [ha, transvection_mul_apply_same, h _ hb j, ite_eq_right hne, mul_zero, add_zero, h _ hb]
  · rw [transvection_mul_apply_of_ne _ _ _ _ ha, h _ hb]

namespace ForwardGauss

variable {P : ℕ → Matrix ι ι K → Prop} {n : ℕ}

lemma pivot (g : ForwardGauss P) (hp : P n A) (h : Clean s A) (hi : i ∉ s) :
    ∃ m ≤ n + 1, ∃ B, P m B ∧ Clean s B ∧ B i i ≠ 0 := by
  by_cases hd : A i i = 0
  · obtain ⟨j, hj, hji⟩ := h.pivot (g.regular hp) hi
    have hne : i ≠ j := by rintro rfl; exact hji hd
    refine ⟨_, le_rfl, _, g.add hp hne (.inl rfl), h.add hj _ _, ?_⟩
    rwa [transvection_mul_apply_same, hd, zero_add, one_mul]
  · exact ⟨_, Nat.le_succ _, _, hp, h, hd⟩

lemma clearColumn (g : ForwardGauss P) (hp : P n A) (h : Clean s A) (hi : i ∉ s)
    (t : Finset ι) (ht : i ∉ t) :
    ∃ m ≤ n + 2 + t.card, ∃ B, P m B ∧ Clean s B ∧ B i i = 1 ∧ ∀ j ∈ t, B j i = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm, B, hp', h', hd⟩ := g.pivot hp h hi
    refine ⟨m + 1, by omega, _, g.scale hp' hd, h'.scale hi _, ?_, by simp⟩
    rw [diagOne, diagonal_mul, ite_eq_left rfl, inv_mul_cancel₀ hd]
  | @insert j t hj ih =>
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨m, hm, B, hp', h', hd, hz⟩ := ih ht.2
    rw [Finset.card_insert_of_notMem hj]
    refine ⟨m + 1, by omega, _, g.add hp' (Ne.symm ht.1) (.inr rfl), h'.add hi _ _, ?_, ?_⟩
    · rwa [transvection_mul_apply_of_ne _ _ _ _ ht.1]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [transvection_mul_apply_same, hd, mul_one, add_neg_cancel]
    · have hne : a ≠ j := fun he => hj (he ▸ ha')
      rw [transvection_mul_apply_of_ne _ _ _ _ hne, hz _ ha']

lemma columns (g : ForwardGauss P) (hp : P 0 A) (s : Finset ι) :
    ∃ n ≤ s.card * (2 + Fintype.card ι), ∃ B, P n B ∧ Clean s B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Nat.zero_le _, _, hp, by simp [Clean]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, B, hB, h⟩ := ih
    let t := Finset.univ.erase i
    obtain ⟨m, hm, C, hC, h', hd, hz⟩ := g.clearColumn hB h hi t (Finset.notMem_erase _ _)
    have ht : t.card ≤ Fintype.card ι := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
    refine ⟨m, by omega, C, hC, fun b hb a => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · split_ifs with he
      · rwa [he]
      · exact hz a (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)
    · exact h' _ hb' _

/-- Propagate to the identity matrix, in a bounded number of steps. -/
theorem reach (g : ForwardGauss P) (hp : P 0 A) :
    ∃ n ≤ Fintype.card ι * (2 + Fintype.card ι), P n 1 := by
  obtain ⟨n, hn, B, hB, h⟩ := g.columns hp Finset.univ
  have he : B = 1 := Matrix.ext fun i j =>
    (h _ (Finset.mem_univ j) i).trans Matrix.one_apply.symm
  exact ⟨n, hn, he ▸ hB⟩

end ForwardGauss

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_MonomialCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic coefficient-cost API. -/

section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}

lemma cost_eq_pow (hr : 0 ≤ r) :
    cost k S r = Submodule.span k (insert 1 (S : Set R)) ^ ⌊r⌋₊ := ite_eq_left hr

lemma cost_eq_bot (hr : r < 0) : cost k S r = ⊥ :=
  ite_eq_right (not_le.mpr hr)

lemma cost_zero : cost k S 0 = 1 := by
  rw [cost_eq_pow le_rfl, Nat.floor_zero, pow_zero]

lemma cost_one : cost k S 1 = Submodule.span k (insert 1 (S : Set R)) := by
  rw [cost_eq_pow zero_le_one, Nat.floor_one, pow_one]

lemma cost_mono (h : r ≤ s) : cost k S r ≤ cost k S s := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr, cost_eq_pow (hr.trans h)]
    refine pow_le_pow_right' ?_ (Nat.floor_mono h)
    exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [cost_eq_bot hr]
    exact bot_le

lemma gen_mem_cost (hx : x ∈ S) : x ∈ cost k S 1 := by
  rw [cost_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)

lemma one_le_cost (hr : 0 ≤ r) : 1 ≤ cost k S r := by
  rw [← cost_zero]
  exact cost_mono hr

lemma one_mem_cost (hr : 0 ≤ r) : (1 : R) ∈ cost k S r :=
  Submodule.one_le.mp (one_le_cost hr)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

lemma BoundedFraction.hasBoundedGenerators {x : K} (h : BoundedFraction u d x) (hb : 1 ≤ b) :
    HasBoundedGenerators u d 1 (fun G => x ∈ cost k G b) :=
  ⟨{x}, by simp, by simpa, fun _ hs =>
    cost_mono hb (gen_mem_cost (hs (Finset.mem_singleton_self x)))⟩

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

section
open Matrix

variable {M A : Matrix I I K} {m : ℕ}

lemma BoundedRowReduction.forward (hM : M.det ≠ 0) (hb : 1 ≤ b) :
    ForwardGauss (BoundedRowReduction u d b M) where
  regular := by
    rintro m A ⟨_, B, ls, _, _, _, he, _⟩
    rw [← he, det_mul, mul_ne_zero_iff] at hM
    exact hM.2
  add := by
    intro m A i j x h hij hx
    have hc : BoundedFraction u (3 ^ m * d) x := by
      rcases hx with rfl | rfl
      · exact BoundedFraction.one
      · exact (h.1 i j).neg
    refine h.step (E := transvection i j (-x)) ?_ ?_ ?_
    · rw [transvection_mul_transvection_same _ _ hij, neg_add_cancel, transvection_zero]
    · intro B hB r s
      by_cases hr : r = i
      · rw [hr, transvection_mul_apply_same]
        exact ((hB i s).add (hc.mul (hB j s))).mono (by omega)
      · rw [transvection_mul_apply_of_ne _ _ _ _ hr]
        exact (hB r s).mono (by omega)
    · exact ((hc.neg.hasBoundedGenerators hb).relax le_rfl (by decide)).imp fun _ hg =>
        .inr ⟨i, j, -x, hij, rfl, hg⟩
  scale := by
    intro m A i h hx
    let x := A i i
    have hc : BoundedFraction u (3 ^ m * d) x := h.1 i i
    have hc' := hc.inv hx
    refine h.step (E := diagOne i x) ?_ ?_ ?_
    · unfold diagOne
      rw [diagonal_mul_diagonal, ← diagonal_one]
      apply congrArg diagonal
      funext j
      split
      · exact mul_inv_cancel₀ hx
      · exact one_mul _
    · intro B hB r s
      rw [diagOne, diagonal_mul]
      split
      · exact (hc'.mul (hB r s)).mono (by omega)
      · rw [one_mul]; exact (hB r s).mono (by omega)
    · refine ((hc.hasBoundedGenerators hb).and (hc'.hasBoundedGenerators hb)).imp fun G hg => ?_
      have ne j : (if j = i then x else 1) ≠ 0 := by split; exact hx; exact one_ne_zero
      refine Or.inl ⟨fun j => Units.mk0 _ (ne j), rfl, ?_⟩
      intro j
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      split
      · exact hg
      · rw [inv_one, and_self]
        exact one_mem_cost (zero_le_one.trans hb)

end

/-! ## Putting the charts together -/

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (b c : Nat) (slots : Slots b c)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

section
def amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_33 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_54 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_29 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_73

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_73

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_4962_1_47

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_85 :
    Nat :=
  ec70991_4962_1_78 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_90 :
    Nat :=
  ec70991_4962_1_80 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_91 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_97 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_57), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 s ec70991_4962_1_57 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_102 :
    Nat :=
  ec70991_4962_1_82 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec70991_4962_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70991_4962_1_57

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_89

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_89

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70991_4962_1_74

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_113 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 → @LE.le.{0} Real Real.instLE ec70991_4962_1_74 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_116 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE n (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n_le r n I ec_h0 A ec_h1 C h

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_117 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_4962_1_90

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_120 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n0 I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_121 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.one I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_123 :
    Nat :=
  ec70991_4962_1_78 ec70991_4962_1_31

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_124 :
    Nat :=
  ec70991_4962_1_106 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_125 :
    Nat :=
  ec70991_4962_1_80 ec70991_4962_1_8

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_130 :
    Nat :=
  ec70991_4962_1_79 ec70991_4962_1_8

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_102

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_133 :
    Nat :=
  ec70991_4962_1_82 ec70991_4962_1_31

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_134 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_4962_1_85

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_144 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_125

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_147 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_4962_1_130

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_150 :
    Nat :=
  ec70991_4962_1_105 ec70991_4962_1_32

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_154 :
    Nat :=
  ec70991_4962_1_106 ec70991_4962_1_32

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70991_4962_1_132

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_164 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec70991_4962_1_132

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_167 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_168 :
    Nat :=
  ec70991_4962_1_105 ec70991_4962_1_58

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_170 :
    Nat :=
  ec70991_4962_1_106 ec70991_4962_1_58

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_172 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_4962_1_150

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_178 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_154

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_181 :
    Nat :=
  ec70991_4962_1_46 ec70991_4962_1_144

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_191 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_170

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_193 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_4962_1_182 n I ec_h0)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_200

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_200

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_212 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_113 r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec70991_4962_1_121 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_213 :
    Nat :=
  Nat.add ec70991_4962_1_134 ec70991_4962_1_133

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_215 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_4962_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70991_4962_1_74 r (ec70991_4962_1_121 r n I ec_h0 A ec_h1 C h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_234 :
    Nat :=
  Nat.add ec70991_4962_1_147 ec70991_4962_1_117

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_236 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_45

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_239 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_64

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70991_4962_1_229

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_246 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_236

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_4962_1_229

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_250 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_57 d) :=
  fun (n : Real) ↦ ec70991_4962_1_103 (ec70991_4962_1_202 n)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_251 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n) ec70991_4962_1_57 (ec70991_4962_1_202 n) :=
  fun (n : Real) ↦ ec70991_4962_1_97 (ec70991_4962_1_202 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_248

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_248

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_257 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_57 d) :=
  fun (n : Real) ↦ ec70991_4962_1_98 (ec70991_4962_1_202 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_261 :
    Nat :=
  ec70991_4962_1_255 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_264 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_94

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_266 :
    Nat :=
  ec70991_4962_1_256 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_267 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_94

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_258

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_258

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_274 :
    Nat :=
  Nat.add ec70991_4962_1_172 ec70991_4962_1_168

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_276 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_253 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_253 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_4962_1_253 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_4962_1_253 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_253 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_253 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_4962_1_253 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_4962_1_253 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_253 I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_253 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_253 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_253 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_4962_1_253 I A C) r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_278 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_122

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_281 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_36 r) ec70991_4962_1_243

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_284 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_9

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_285 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_252 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_252 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_4962_1_252 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_4962_1_252 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_252 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_252 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_4962_1_252 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_4962_1_252 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_252 I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_252 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_252 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_252 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_4962_1_252 I A C) r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_286 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_267

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_287 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_9

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_288 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_122

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_292 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_67

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_293 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_157

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_296 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_67

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_297 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_288

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_300 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_284

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_294

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_304 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_294

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_308 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_4962_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70991_4962_1_74)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_4962_1_211 ec70991_4962_1_74 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_311 :
    Nat :=
  ec70991_4962_1_303 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_312 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_95

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_317 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_95

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_318 :
    Nat :=
  ec70991_4962_1_304 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_319 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_4962_1_292

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_322 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_68

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_326 :
    Nat :=
  ec70991_4962_1_13 ec70991_4962_1_300

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_329 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_2

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_330 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_2

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_332 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_4962_1_324 r I A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_4962_1_324 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_4962_1_324 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_333 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_312

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_335 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_119

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_341 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_86

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_342 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_119

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_344 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_318

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_348 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_60

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_350 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_60

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_351 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_4962_1_335

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_353 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_156

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_359 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_327 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_327 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (ec70991_4962_1_327 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_327 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_327 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_327 r I A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_327 r I A C)))))))))))))) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true n (ec70991_4962_1_327 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_360 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_136

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_364 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_156

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_365 :
    Nat :=
  ec70991_4962_1_46 ec70991_4962_1_344

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_369 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_142

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_372 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_101

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_373 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_350

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_374 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_171

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_375 :
    Nat :=
  Nat.add ec70991_4962_1_274 ec70991_4962_1_124

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_378 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_171

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_379 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_4962_1_353

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_380 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_4962_1_364

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_381 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_101

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_382 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_4962_1_324 r I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_4962_1_324 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_4962_1_324 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 2) (ec70991_4962_1_324 r I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_386 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 ec70991_4962_1_89 ec70991_4962_1_299 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_389 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_4962_1_369

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_390 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_114

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_393 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_173

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_394 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_190

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_395 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_4962_1_372

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_4962_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_4962_1_383

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_398 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_4962_1_383 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_4962_1_383 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_4962_1_383 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_4962_1_383

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_399 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_114

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_403 :
    Real → (I : Type) → Fintype.{0} I → Real :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_194 n I ec_h0) ec70991_4962_1_243

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_404 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_373

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_406 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_149

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_407 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_203

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_408 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_4962_1_393

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_409 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_141

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_410 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_141

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_414 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_4962_1_390

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_416 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_203

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_417 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_189

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_418 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_189

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_419 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 ec70991_4962_1_73 ec70991_4962_1_349 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_420 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352 ec70991_4962_1_57 ec70991_4962_1_352 :=
  ec70991_4962_1_97 ec70991_4962_1_352

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_422 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_57 d) :=
  ec70991_4962_1_98 ec70991_4962_1_352

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_428 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_57 d) :=
  ec70991_4962_1_103 ec70991_4962_1_352

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_431 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_4962_1_410

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_432 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_174

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_433 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_4962_1_409

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_434 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_217

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_435 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_196

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_437 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_217

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_438 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_169

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_441 :
    Nat :=
  ec70991_4962_1_256 ec70991_4962_1_231

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_443 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_184

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_444 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_186

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_445 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_184

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_448 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_221

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_449 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_186

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_450 :
    Nat :=
  ec70991_4962_1_255 ec70991_4962_1_231

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_453 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_197

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_455 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_197

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_457 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_230

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_459 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_218

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_461 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_220

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_462 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_218

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_465 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_245

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_466 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_245

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_469 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_228

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_470 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_233

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_471 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_4962_1_462

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_472 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_228

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_476 :
    Nat :=
  Nat.add ec70991_4962_1_246 ec70991_4962_1_293

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_477 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_240

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_478 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_242

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_479 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_240

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_481 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_242

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_482 :
    Nat :=
  Nat.add ec70991_4962_1_191 ec70991_4962_1_375

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_483 :
    Nat :=
  Nat.add ec70991_4962_1_278 ec70991_4962_1_264

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_487 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_263

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_488 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_263

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_489 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_259

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_490 :
    Nat :=
  ec70991_4962_1_303 ec70991_4962_1_283

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_492 :
    Nat :=
  ec70991_4962_1_304 ec70991_4962_1_283

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_494 :
    Nat :=
  Nat.add ec70991_4962_1_286 ec70991_4962_1_293

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_496 :
    Nat :=
  Nat.add ec70991_4962_1_297 ec70991_4962_1_293

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_498 :
    Nat :=
  Nat.add ec70991_4962_1_287 ec70991_4962_1_364

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_500 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n) ec70991_4962_1_31 ec70991_4962_1_153 :=
  fun (n : Real) ↦ ec70991_4962_1_91 (ec70991_4962_1_202 n) ec70991_4962_1_31 n ec70991_4962_1_153 (ec70991_4962_1_251 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_504 :
    Nat :=
  Nat.add ec70991_4962_1_319 ec70991_4962_1_342

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_505 :
    Nat :=
  Nat.add ec70991_4962_1_353 ec70991_4962_1_296

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_506 :
    Nat :=
  ec70991_4962_1_13 ec70991_4962_1_498

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_507 :
    Nat :=
  Nat.add ec70991_4962_1_261 ec70991_4962_1_407

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_509 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_505

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_511 :
    Nat :=
  Nat.add ec70991_4962_1_374 ec70991_4962_1_317

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_513 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_507

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_517 :
    Nat :=
  Nat.add ec70991_4962_1_393 ec70991_4962_1_322

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_520 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_511

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_521 :
    Nat :=
  Nat.add ec70991_4962_1_311 ec70991_4962_1_409

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_523 :
    Nat :=
  Nat.add ec70991_4962_1_379 ec70991_4962_1_351

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_525 :
    Nat :=
  ec70991_4962_1_17 ec70991_4962_1_517

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_527 :
    Nat :=
  Nat.add ec70991_4962_1_417 ec70991_4962_1_341

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_530 :
    Nat :=
  ec70991_4962_1_46 ec70991_4962_1_521

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_532 :
    Nat :=
  Nat.add ec70991_4962_1_333 ec70991_4962_1_434

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_534 :
    Nat :=
  Nat.add ec70991_4962_1_365 ec70991_4962_1_404

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_536 :
    Nat :=
  Nat.add ec70991_4962_1_239 ec70991_4962_1_483

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_537 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec70991_4962_1_527

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_540 :
    Nat :=
  Nat.add ec70991_4962_1_416 ec70991_4962_1_378

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_541 :
    Nat :=
  Nat.add ec70991_4962_1_395 ec70991_4962_1_399

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_543 :
    Nat :=
  Nat.add ec70991_4962_1_410 ec70991_4962_1_381

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_547 :
    Nat :=
  ec70991_4962_1_24 ec70991_4962_1_536

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_548 :
    Nat :=
  ec70991_4962_1_41 ec70991_4962_1_532

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_550 :
    Nat :=
  Nat.add ec70991_4962_1_408 ec70991_4962_1_389

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_551 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_540

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_553 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_543

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_556 :
    Nat :=
  Nat.add ec70991_4962_1_348 ec70991_4962_1_455

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_557 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec70991_4962_1_550

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_559 :
    Nat :=
  Nat.add ec70991_4962_1_360 ec70991_4962_1_465

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_561 :
    Nat :=
  Nat.add ec70991_4962_1_431 ec70991_4962_1_414

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_563 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_556

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_564 :
    Nat :=
  Nat.add ec70991_4962_1_448 ec70991_4962_1_418

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_566 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_559

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_567 :
    Nat :=
  Nat.add ec70991_4962_1_432 ec70991_4962_1_444

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_568 :
    Nat :=
  Nat.add ec70991_4962_1_437 ec70991_4962_1_450

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_570 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_229 :=
  ec70991_4962_1_113 ec70991_4962_1_229 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_4962_1_229 ec70991_4962_1_74 ec70991_4962_1_325)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_571 :
    Nat :=
  ec70991_4962_1_17 ec70991_4962_1_564

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_572 :
    Nat :=
  Nat.add ec70991_4962_1_330 ec70991_4962_1_492

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_573 :
    Nat :=
  Nat.add ec70991_4962_1_504 ec70991_4962_1_266

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_576 :
    Nat :=
  Nat.add ec70991_4962_1_445 ec70991_4962_1_453

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_578 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_573

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_579 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_572

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_581 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n)) ec70991_4962_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_57 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70991_4962_1_257 n (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70991_4962_1_500 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_583 :
    Nat :=
  Nat.add ec70991_4962_1_471 ec70991_4962_1_443

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_584 :
    Nat :=
  Nat.add ec70991_4962_1_457 ec70991_4962_1_466

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_587 :
    Nat :=
  Nat.add ec70991_4962_1_470 ec70991_4962_1_452

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_588 :
    Nat :=
  Nat.add ec70991_4962_1_326 ec70991_4962_1_506

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_590 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_583

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_591 :
    Nat :=
  Nat.add ec70991_4962_1_489 ec70991_4962_1_449

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_592 :
    Nat :=
  Nat.add ec70991_4962_1_469 ec70991_4962_1_459

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_597 :
    Nat :=
  ec70991_4962_1_1 ec70991_4962_1_587

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_598 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 ec70991_4962_1_58 ec70991_4962_1_206 :=
  ec70991_4962_1_384 ec70991_4962_1_58 ec70991_4962_1_47 ec70991_4962_1_206 ec70991_4962_1_387

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_599 :
    Nat :=
  ec70991_4962_1_1 ec70991_4962_1_592

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_601 :
    Nat :=
  Nat.add ec70991_4962_1_473 ec70991_4962_1_479

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_602 :
    Nat :=
  Nat.add ec70991_4962_1_487 ec70991_4962_1_472

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_603 :
    Nat :=
  Nat.add ec70991_4962_1_488 ec70991_4962_1_472

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_605 :
    Nat :=
  Nat.add ec70991_4962_1_490 ec70991_4962_1_472

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_609 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_603

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_613 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_605

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_614 :
    Nat :=
  Nat.add ec70991_4962_1_541 ec70991_4962_1_329

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_618 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_614

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_620 :
    Nat :=
  Nat.add ec70991_4962_1_494 ec70991_4962_1_496

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_621 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 ec70991_4962_1_8 ec70991_4962_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 ec70991_4962_1_8 ec70991_4962_1_229 ec70991_4962_1_129 ec70991_4962_1_419

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_622 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352 ec70991_4962_1_31 ec70991_4962_1_153 :=
  ec70991_4962_1_91 ec70991_4962_1_352 ec70991_4962_1_31 ec70991_4962_1_211 ec70991_4962_1_153 ec70991_4962_1_420

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_625 :
    Nat :=
  Nat.add ec70991_4962_1_568 ec70991_4962_1_394

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_626 :
    Nat :=
  Nat.add ec70991_4962_1_567 ec70991_4962_1_406

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_627 :
    Nat :=
  ec70991_4962_1_41 ec70991_4962_1_625

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_629 :
    Nat :=
  Nat.add ec70991_4962_1_547 ec70991_4962_1_476

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_630 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_626

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_632 :
    Nat :=
  Nat.add ec70991_4962_1_576 ec70991_4962_1_438

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_633 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_632

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_635 :
    Nat :=
  Nat.add ec70991_4962_1_584 ec70991_4962_1_435

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_636 :
    Nat :=
  Nat.add ec70991_4962_1_509 ec70991_4962_1_523

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_637 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_635

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_643 :
    Nat :=
  Nat.add ec70991_4962_1_477 ec70991_4962_1_591

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_644 :
    Nat :=
  Nat.add ec70991_4962_1_461 ec70991_4962_1_601

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 ec70991_4962_1_32 ec70991_4962_1_135 :=
  ec70991_4962_1_384 ec70991_4962_1_32 ec70991_4962_1_50 ec70991_4962_1_135 ec70991_4962_1_598

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_647 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_644

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_648 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_643

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_649 :
    Nat :=
  Nat.add ec70991_4962_1_478 ec70991_4962_1_602

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_652 :
    Nat :=
  ec70991_4962_1_7 ec70991_4962_1_649

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_653 :
    Nat :=
  Nat.add ec70991_4962_1_513 ec70991_4962_1_578

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_657 :
    Nat :=
  Nat.add ec70991_4962_1_557 ec70991_4962_1_571

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_658 :
    Nat :=
  Nat.add ec70991_4962_1_530 ec70991_4962_1_590

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_661 :
    Nat :=
  Nat.add ec70991_4962_1_609 ec70991_4962_1_534

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_663 :
    Nat :=
  Nat.add ec70991_4962_1_563 ec70991_4962_1_599

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_666 :
    Nat :=
  Nat.add ec70991_4962_1_561 ec70991_4962_1_613

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_668 :
    Nat :=
  Nat.add ec70991_4962_1_520 ec70991_4962_1_627

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_671 :
    Nat :=
  Nat.add ec70991_4962_1_579 ec70991_4962_1_618

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_674 :
    Nat :=
  Nat.add ec70991_4962_1_537 ec70991_4962_1_637

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_677 :
    Nat :=
  Nat.add ec70991_4962_1_597 ec70991_4962_1_630

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_680 :
    Nat :=
  Nat.add ec70991_4962_1_548 ec70991_4962_1_653

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_682 :
    Nat :=
  Nat.add ec70991_4962_1_525 ec70991_4962_1_657

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_687 :
    Nat :=
  Nat.add ec70991_4962_1_538 ec70991_4962_1_665

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_690 :
    Nat :=
  Nat.add ec70991_4962_1_553 ec70991_4962_1_666

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_693 :
    Nat :=
  Nat.add ec70991_4962_1_551 ec70991_4962_1_668

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_695 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_200 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_696 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_248 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_697 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_699 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_248 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_701 :
    Nat :=
  Nat.add ec70991_4962_1_633 ec70991_4962_1_652

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_702 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_703 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_704 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_200 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_705 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_706 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_707 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_708 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_709 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_710 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_711 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_712 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_713 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_714 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_715 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_716 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_700 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_4962_1_700 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_717 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_718 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_698 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_4962_1_698 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_720 :
    Nat :=
  Nat.add ec70991_4962_1_566 ec70991_4962_1_674

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_722 :
    Nat :=
  Nat.add ec70991_4962_1_647 ec70991_4962_1_648

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_735 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_737 :
    Nat :=
  Nat.add ec70991_4962_1_588 ec70991_4962_1_680

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_739 :
    Nat :=
  Nat.add ec70991_4962_1_658 ec70991_4962_1_671

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_745 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_294 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_746 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_747 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_748 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_294 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_749 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_750 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_751 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_752 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_753 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_754 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_755 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_756 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_757 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_4962_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_758 :
    Nat :=
  Nat.add ec70991_4962_1_636 ec70991_4962_1_693

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_769 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_772 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_4962_1_760 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_774 :
    Nat :=
  Nat.add ec70991_4962_1_663 ec70991_4962_1_701

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_775 :
    Nat :=
  Nat.add ec70991_4962_1_677 ec70991_4962_1_722

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_777 :
    Nat :=
  Nat.add ec70991_4962_1_661 ec70991_4962_1_739

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_781 :
    Nat :=
  Nat.add ec70991_4962_1_690 ec70991_4962_1_774

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_783 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_231 (ec70991_4962_1_684 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_231 (ec70991_4962_1_36 r) (ec70991_4962_1_684 r n I A C) (ec70991_4962_1_703 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_784 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_185 (ec70991_4962_1_678 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_185 (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_678 r n I ec_h0 A C) (ec70991_4962_1_705 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_786 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70991_4962_1_57 ec70991_4962_1_352 (Nat.add ec70991_4962_1_163 ec70991_4962_1_213) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_211 (nat_lit 0) ec70991_4962_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_4962_1_425) (ec70991_4962_1_429 ec70991_4962_1_31 ec70991_4962_1_211 ec70991_4962_1_153 ec70991_4962_1_420) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_4962_1_425 ec70991_4962_1_163 ec70991_4962_1_213 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_4962_1_425 ec70991_4962_1_132 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_4962_1_425 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_4962_1_425) (ec70991_4962_1_423 (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_4962_1_622) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_4962_1_425 ec70991_4962_1_108 ec70991_4962_1_211 ec70991_4962_1_134 ec70991_4962_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_4962_1_425 ec70991_4962_1_74 ec70991_4962_1_85 (nat_lit 10) (ec70991_4962_1_429 (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_4962_1_622)) (ec70991_4962_1_423 ec70991_4962_1_31 ec70991_4962_1_211 ec70991_4962_1_153 ec70991_4962_1_420) ec70991_4962_1_308))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_787 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_211 n ec70991_4962_1_786 (ec70991_4962_1_120 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_788 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_4962_1_211) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70991_4962_1_211 n (ec70991_4962_1_120 r n I ec_h0 A ec_h1 C h) ec70991_4962_1_786

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_789 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_4962_1_96 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec70991_4962_1_96 I A C) (ec70991_4962_1_787 r n I ec_h0 A ec_h1 C h) (ec70991_4962_1_116 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_790 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_96 I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true n (ec70991_4962_1_96 I A C) (ec70991_4962_1_116 r n I ec_h0 A ec_h1 C h) (ec70991_4962_1_787 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_791 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_283 (ec70991_4962_1_736 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_283 ec70991_4962_1_235 (ec70991_4962_1_736 r n I ec_h0 A C) (ec70991_4962_1_746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_792 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_252 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_4962_1_285 r I A C).1 ((ec70991_4962_1_205 I A C).1 (ec70991_4962_1_789 r n I ec_h0 A ec_h1 C h)) (ec70991_4962_1_212 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_793 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_4962_1_276 r I A C).1 ((ec70991_4962_1_204 I A C).1 (ec70991_4962_1_789 r n I ec_h0 A ec_h1 C h)) (ec70991_4962_1_212 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_794 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_4962_1_253 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_4962_1_253 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_4962_1_276 r I A C).2.2.2.2.2.2.2.2.2.2.1 (ec70991_4962_1_793 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_795 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_177 (ec70991_4962_1_641 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_177 (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_641 r n I ec_h0 A C) (ec70991_4962_1_784 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_796 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_217 (ec70991_4962_1_670 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_217 (ec70991_4962_1_272 I A C) (ec70991_4962_1_670 r n I A C) (ec70991_4962_1_783 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_799 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)) (ec70991_4962_1_324 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_200 ec70991_4962_1_157) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_157 (ec70991_4962_1_324 r I A C) (ec70991_4962_1_595 r n I ec_h0 A C) (ec70991_4962_1_795 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_800 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_157 (ec70991_4962_1_595 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_157 (ec70991_4962_1_324 r I A C) (ec70991_4962_1_595 r n I ec_h0 A C) (ec70991_4962_1_795 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_801 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_203 (ec70991_4962_1_654 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_203 ec70991_4962_1_235 (ec70991_4962_1_654 r n I A C) (ec70991_4962_1_796 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_802 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_263 (ec70991_4962_1_719 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_263 (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_719 r n I ec_h0 A C) (ec70991_4962_1_791 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_804 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_122 (ec70991_4962_1_569 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_122 r (ec70991_4962_1_569 r n I ec_h0 A C) (ec70991_4962_1_800 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_806 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_190 (ec70991_4962_1_619 n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_190 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_619 n I A C) (ec70991_4962_1_801 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_807 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_94 (ec70991_4962_1_546 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_94 n (ec70991_4962_1_546 r n I ec_h0 A C) (ec70991_4962_1_804 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_809 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_242 (ec70991_4962_1_686 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_242 (ec70991_4962_1_194 n I ec_h0) (ec70991_4962_1_686 r n I A C) (ec70991_4962_1_802 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_810 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_171 (ec70991_4962_1_586 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_171 (ec70991_4962_1_29 n) (ec70991_4962_1_586 I A C) (ec70991_4962_1_806 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_811 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_64 (ec70991_4962_1_501 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_64 (ec70991_4962_1_118 r n) (ec70991_4962_1_501 r n I ec_h0 A C) (ec70991_4962_1_807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_815 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)) ec70991_4962_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_248 ec70991_4962_1_156) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_699 r n I A C ec70991_4962_1_156 ec70991_4962_1_229 (ec70991_4962_1_502 I A C) (ec70991_4962_1_810 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_816 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_248 ec70991_4962_1_156) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_696 r n I A C ec70991_4962_1_156 ec70991_4962_1_229 (ec70991_4962_1_502 I A C) (ec70991_4962_1_810 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_817 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_156 (ec70991_4962_1_502 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_156 ec70991_4962_1_229 (ec70991_4962_1_502 I A C) (ec70991_4962_1_810 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_818 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (ec70991_4962_1_29 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_294 ec70991_4962_1_228) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_228 (ec70991_4962_1_29 n) (ec70991_4962_1_679 r I A C) (ec70991_4962_1_809 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_819 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_228 (ec70991_4962_1_679 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_228 (ec70991_4962_1_29 n) (ec70991_4962_1_679 r I A C) (ec70991_4962_1_809 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_821 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_119 (ec70991_4962_1_460 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_119 ec70991_4962_1_47 (ec70991_4962_1_460 I A C) (ec70991_4962_1_817 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_825 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_95 ec70991_4962_1_313 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_95 (ec70991_4962_1_137 I A C) ec70991_4962_1_313 (ec70991_4962_1_821 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_826 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21136) ec70991_4962_1_295 (ec70991_4962_1_759 r n I A C)) (ec70991_4962_1_29 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_295 ec70991_4962_1_233) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_764 r n I A C ec70991_4962_1_233 (ec70991_4962_1_29 n) (ec70991_4962_1_688 r n I A C) (ec70991_4962_1_814 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_829 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_218 (ec70991_4962_1_672 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_218 (ec70991_4962_1_137 I A C) (ec70991_4962_1_672 r I A C) (ec70991_4962_1_819 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_830 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_67 ec70991_4962_1_224 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_67 ec70991_4962_1_50 ec70991_4962_1_224 (ec70991_4962_1_825 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_832 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) ec70991_4962_1_9 ec70991_4962_1_126 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_697 r n I A C ec70991_4962_1_9 ec70991_4962_1_74 ec70991_4962_1_126 (ec70991_4962_1_830 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_833 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_197 (ec70991_4962_1_662 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_197 (ec70991_4962_1_36 r) (ec70991_4962_1_662 r I A C) (ec70991_4962_1_829 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_837 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_184 (ec70991_4962_1_640 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_184 (ec70991_4962_1_272 I A C) (ec70991_4962_1_640 r I A C) (ec70991_4962_1_833 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_841 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_169 ec70991_4962_1_585 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_169 (ec70991_4962_1_346 r I A C) ec70991_4962_1_585 (ec70991_4962_1_837 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_843 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_141 ec70991_4962_1_499 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_141 ec70991_4962_1_229 ec70991_4962_1_499 (ec70991_4962_1_841 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_844 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_294 ec70991_4962_1_141) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_141 ec70991_4962_1_229 ec70991_4962_1_499 (ec70991_4962_1_841 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_845 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) ec70991_4962_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_294 ec70991_4962_1_141) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_141 ec70991_4962_1_229 ec70991_4962_1_499 (ec70991_4962_1_841 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_847 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_114 ec70991_4962_1_458 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_114 ec70991_4962_1_47 ec70991_4962_1_458 (ec70991_4962_1_843 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_848 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_101 ec70991_4962_1_362 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_101 ec70991_4962_1_50 ec70991_4962_1_362 (ec70991_4962_1_847 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_850 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_60 ec70991_4962_1_222 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_60 ec70991_4962_1_111 ec70991_4962_1_222 (ec70991_4962_1_848 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_854 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) ec70991_4962_1_2 ec70991_4962_1_151 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_747 r n I ec_h0 A C ec70991_4962_1_2 ec70991_4962_1_53 ec70991_4962_1_151 (ec70991_4962_1_850 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_858 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_235 ec70991_4962_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_330 ec70991_4962_1_492) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C ec70991_4962_1_53 ec70991_4962_1_235 ec70991_4962_1_330 ec70991_4962_1_492 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_2 ec70991_4962_1_53 ec70991_4962_1_151 (ec70991_4962_1_850 r n I ec_h0 A C)) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_283 ec70991_4962_1_235 (ec70991_4962_1_736 r n I ec_h0 A C) (ec70991_4962_1_746 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_859 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 593)) ec70991_4962_1_344) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_344 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_744 r n I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_318 (ec70991_4962_1_751 r n I ec_h0 A C) (ec70991_4962_1_748 r n I ec_h0 A C (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17040)) (ec70991_4962_1_854 r n I ec_h0 A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_862 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_4962_1_29 n) (ec70991_4962_1_137 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_470 ec70991_4962_1_452) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_769 r n I A C (ec70991_4962_1_29 n) (ec70991_4962_1_137 I A C) ec70991_4962_1_470 ec70991_4962_1_452 (ec70991_4962_1_763 r n I A C ec70991_4962_1_233 (ec70991_4962_1_29 n) (ec70991_4962_1_688 r n I A C) (ec70991_4962_1_814 r n I A C)) (ec70991_4962_1_839 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_863 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_330 ec70991_4962_1_492) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_858 r n I ec_h0 A C ec70991_4962_1_270

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_869 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_478 ec70991_4962_1_602) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_750 r n I ec_h0 A C (ec70991_4962_1_194 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_29 n)) ec70991_4962_1_478 ec70991_4962_1_602 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_242 (ec70991_4962_1_194 n I ec_h0) (ec70991_4962_1_686 r n I A C) (ec70991_4962_1_802 r n I ec_h0 A C)) (ec70991_4962_1_757 r n I ec_h0 A C (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_29 n) ec70991_4962_1_487 ec70991_4962_1_472 (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_263 (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_719 r n I ec_h0 A C) (ec70991_4962_1_791 r n I ec_h0 A C)) (ec70991_4962_1_818 r n I ec_h0 A C)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.true (ec70991_4962_1_81 I ec_h0) n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec70991_4962_1_57 (ec70991_4962_1_202 n) (Nat.add ec70991_4962_1_213 ec70991_4962_1_164) ec70991_4962_1_74 n ec70991_4962_1_102 ec70991_4962_1_123 (ec70991_4962_1_581 n) (ec70991_4962_1_250 n ec70991_4962_1_31 n ec70991_4962_1_153 (ec70991_4962_1_251 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_4962_1_254 n) ec70991_4962_1_213 ec70991_4962_1_164 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_4962_1_254 n) ec70991_4962_1_108 n ec70991_4962_1_134 ec70991_4962_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_254 n) ec70991_4962_1_74 ec70991_4962_1_85 (nat_lit 10) (ec70991_4962_1_250 n (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec70991_4962_1_500 n))) (ec70991_4962_1_257 n ec70991_4962_1_31 n ec70991_4962_1_153 (ec70991_4962_1_251 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70991_4962_1_108 ec70991_4962_1_211 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_4962_1_211 ec70991_4962_1_108 ec70991_4962_1_308) (ec70991_4962_1_120 r n I ec_h0 A ec_h1 C h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_254 n) ec70991_4962_1_132 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_254 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_4962_1_254 n)) (ec70991_4962_1_581 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_870 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_194 n I ec_h0) ec70991_4962_1_243) (Nat.add ec70991_4962_1_481 ec70991_4962_1_433) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_757 r n I ec_h0 A C (ec70991_4962_1_194 n I ec_h0) ec70991_4962_1_243 ec70991_4962_1_481 ec70991_4962_1_433 (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_242 (ec70991_4962_1_194 n I ec_h0) (ec70991_4962_1_686 r n I A C) (ec70991_4962_1_802 r n I ec_h0 A C)) (ec70991_4962_1_753 r n I ec_h0 A C ec70991_4962_1_229 ec70991_4962_1_409 (nat_lit 2) (ec70991_4962_1_845 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_881 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_488 ec70991_4962_1_472) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_750 r n I ec_h0 A C (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_29 n) ec70991_4962_1_488 ec70991_4962_1_472 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_263 (ec70991_4962_1_107 I ec_h0) (ec70991_4962_1_719 r n I ec_h0 A C) (ec70991_4962_1_791 r n I ec_h0 A C)) (ec70991_4962_1_818 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec70991_4962_1_81 I ec_h0) n (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ci I ec_h0 A ec_h1 C n r h) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70991_4962_1_30 I ec_h0)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_4962_1_29 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_235 (ec70991_4962_1_29 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_53 ec70991_4962_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70991_4962_1_89 ec70991_4962_1_299 (Nat.add ec70991_4962_1_178 ec70991_4962_1_482) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_53 (nat_lit 0) (ec70991_4962_1_105 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_4962_1_383) (ec70991_4962_1_385 (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70991_4962_1_645) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70991_4962_1_398 ec70991_4962_1_178 ec70991_4962_1_482 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_4962_1_383 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_50 (nat_lit 0) ec70991_4962_1_154 ec70991_4962_1_396 (ec70991_4962_1_386 ec70991_4962_1_32 ec70991_4962_1_50 ec70991_4962_1_135 ec70991_4962_1_598) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_229 ec70991_4962_1_50 ec70991_4962_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_4962_1_50 ec70991_4962_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (ec70991_4962_1_398 ec70991_4962_1_191 ec70991_4962_1_375 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_4962_1_383 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_47 (nat_lit 0) ec70991_4962_1_170 ec70991_4962_1_396 (ec70991_4962_1_386 ec70991_4962_1_58 ec70991_4962_1_47 ec70991_4962_1_206 ec70991_4962_1_387) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec70991_4962_1_73 ec70991_4962_1_349 (Nat.add ec70991_4962_1_181 ec70991_4962_1_234) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_47 (nat_lit 0) (ec70991_4962_1_79 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_4962_1_424) (ec70991_4962_1_428 (nat_lit 1) ec70991_4962_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70991_4962_1_621) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_4962_1_424 ec70991_4962_1_181 ec70991_4962_1_234 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_4962_1_424 ec70991_4962_1_144 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_4962_1_424 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_229 (nat_lit 0) ec70991_4962_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_4962_1_424) (ec70991_4962_1_422 ec70991_4962_1_8 ec70991_4962_1_229 ec70991_4962_1_129 ec70991_4962_1_419) ec70991_4962_1_570)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_4962_1_424 ec70991_4962_1_249 ec70991_4962_1_84 ec70991_4962_1_147 ec70991_4962_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_4962_1_424 ec70991_4962_1_229 ec70991_4962_1_130 (nat_lit 594) (ec70991_4962_1_428 ec70991_4962_1_8 ec70991_4962_1_229 ec70991_4962_1_129 ec70991_4962_1_419)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_4962_1_424 ec70991_4962_1_47 ec70991_4962_1_90 (nat_lit 256) (ec70991_4962_1_422 (nat_lit 1) ec70991_4962_1_47 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec70991_4962_1_621)) ec70991_4962_1_167))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_4962_1_383 ec70991_4962_1_155 ec70991_4962_1_53 ec70991_4962_1_274 ec70991_4962_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70991_4962_1_383 ec70991_4962_1_77 ec70991_4962_1_47 ec70991_4962_1_172 ec70991_4962_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_4962_1_383 ec70991_4962_1_50 ec70991_4962_1_150 (nat_lit 1) (ec70991_4962_1_385 ec70991_4962_1_32 ec70991_4962_1_50 ec70991_4962_1_135 ec70991_4962_1_598)) (ec70991_4962_1_385 ec70991_4962_1_58 ec70991_4962_1_47 ec70991_4962_1_206 ec70991_4962_1_387)) (ec70991_4962_1_386 (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec70991_4962_1_645) ec70991_4962_1_165)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_4962_1_235 ec70991_4962_1_53 ec70991_4962_1_270)) (ec70991_4962_1_788 r n I ec_h0 A ec_h1 C h))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_882 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_272 I A C) (ec70991_4962_1_158 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_471 ec70991_4962_1_443) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C (ec70991_4962_1_158 I A C) (ec70991_4962_1_272 I A C) ec70991_4962_1_471 ec70991_4962_1_443 (ec70991_4962_1_749 r n I ec_h0 A C (ec70991_4962_1_137 I A C) ec70991_4962_1_462 (nat_lit 4) (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_218 (ec70991_4962_1_137 I A C) (ec70991_4962_1_672 r I A C) (ec70991_4962_1_819 r n I ec_h0 A C))) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_184 (ec70991_4962_1_272 I A C) (ec70991_4962_1_640 r I A C) (ec70991_4962_1_833 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_883 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_471 ec70991_4962_1_443) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_882 r n I ec_h0 A C (ec70991_4962_1_210 I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_886 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_404 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_365 ec70991_4962_1_404) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_365 ec70991_4962_1_404 Bool.true Bool.false (ec70991_4962_1_859 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_888 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_572) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_572 Bool.false (nat_lit 255) (ec70991_4962_1_863 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_889 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r))) (Nat.add ec70991_4962_1_445 ec70991_4962_1_453) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_752 r n I ec_h0 A C (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r) ec70991_4962_1_445 ec70991_4962_1_453 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_184 (ec70991_4962_1_272 I A C) (ec70991_4962_1_640 r I A C) (ec70991_4962_1_833 r n I ec_h0 A C)) (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_197 (ec70991_4962_1_36 r) (ec70991_4962_1_662 r I A C) (ec70991_4962_1_829 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_893 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_4962_1_649) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_649 Bool.false (nat_lit 127) (ec70991_4962_1_869 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_894 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_4962_1_603) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_603 Bool.false (nat_lit 127) (ec70991_4962_1_881 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_895 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_4962_1_583) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_583 Bool.false (nat_lit 127) (ec70991_4962_1_883 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_898 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (ec70991_4962_1_346 r I A C) ec70991_4962_1_438 → @Eq.{1} Real (ec70991_4962_1_346 r I A C) (ec70991_4962_1_307 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_576 ec70991_4962_1_438) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C (ec70991_4962_1_307 r I A C) (ec70991_4962_1_346 r I A C) ec70991_4962_1_576 ec70991_4962_1_438 (ec70991_4962_1_889 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_899 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_579 ec70991_4962_1_618) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_579 ec70991_4962_1_618 Bool.false Bool.false (ec70991_4962_1_888 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_900 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_470 ec70991_4962_1_452) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_862 r n I A C (ec70991_4962_1_790 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_901 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_534 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_609 ec70991_4962_1_534) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_609 ec70991_4962_1_534 Bool.false Bool.true (ec70991_4962_1_894 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_905 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 511)) ec70991_4962_1_587) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_587 Bool.false (nat_lit 511) (ec70991_4962_1_900 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_909 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_4962_1_346 r I A C)) (ec70991_4962_1_303 ec70991_4962_1_169) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17040) ec70991_4962_1_294 (Nat.add (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_4962_1_303 ec70991_4962_1_169) (Nat.add ec70991_4962_1_481 ec70991_4962_1_433))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) (Nat.add ec70991_4962_1_481 ec70991_4962_1_433) (ec70991_4962_1_303 ec70991_4962_1_169) (ec70991_4962_1_870 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_912 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_630 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_597 ec70991_4962_1_630) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_597 ec70991_4962_1_630 Bool.false Bool.false (ec70991_4962_1_905 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_914 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_347 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_271 I A C) (ec70991_4962_1_36 r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_477 ec70991_4962_1_591) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_770 r n I A C (ec70991_4962_1_347 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_271 I A C) (ec70991_4962_1_36 r)) ec70991_4962_1_477 ec70991_4962_1_591 (ec70991_4962_1_763 r n I A C ec70991_4962_1_240 (ec70991_4962_1_347 r I A C) (ec70991_4962_1_694 r n I A C) (ec70991_4962_1_805 r n I A C)) (ec70991_4962_1_772 r n I A C (ec70991_4962_1_271 I A C) (ec70991_4962_1_36 r) ec70991_4962_1_489 ec70991_4962_1_449 (ec70991_4962_1_764 r n I A C ec70991_4962_1_259 (ec70991_4962_1_271 I A C) (ec70991_4962_1_738 r n I A C) (ec70991_4962_1_797 r n I A C)) (ec70991_4962_1_764 r n I A C ec70991_4962_1_186 (ec70991_4962_1_36 r) (ec70991_4962_1_651 r I A C) (ec70991_4962_1_838 r n I A C)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_915 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_4962_1_111 (ec70991_4962_1_36 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_348 ec70991_4962_1_455) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_750 r n I ec_h0 A C ec70991_4962_1_111 (ec70991_4962_1_36 r) ec70991_4962_1_348 ec70991_4962_1_455 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_60 ec70991_4962_1_111 ec70991_4962_1_222 (ec70991_4962_1_848 r n I ec_h0 A C)) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_197 (ec70991_4962_1_36 r) (ec70991_4962_1_662 r I A C) (ec70991_4962_1_829 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_916 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_348 ec70991_4962_1_455) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_915 r n I ec_h0 A C (ec70991_4962_1_215 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_917 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_54 n (ec70991_4962_1_347 r I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_461 ec70991_4962_1_601) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_770 r n I A C (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_54 n (ec70991_4962_1_347 r I A C)) ec70991_4962_1_461 ec70991_4962_1_601 (ec70991_4962_1_763 r n I A C ec70991_4962_1_220 (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_673 r I A C) (ec70991_4962_1_827 r n I A C)) (ec70991_4962_1_772 r n I A C (ec70991_4962_1_29 n) (ec70991_4962_1_347 r I A C) ec70991_4962_1_473 ec70991_4962_1_479 (ec70991_4962_1_826 r n I A C) (ec70991_4962_1_764 r n I A C ec70991_4962_1_240 (ec70991_4962_1_347 r I A C) (ec70991_4962_1_694 r n I A C) (ec70991_4962_1_805 r n I A C)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_920 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r))) (Nat.add ec70991_4962_1_432 ec70991_4962_1_444) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_771 r n I A C (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r) ec70991_4962_1_432 ec70991_4962_1_444 (ec70991_4962_1_763 r n I A C ec70991_4962_1_174 (ec70991_4962_1_272 I A C) (ec70991_4962_1_624 r I A C) (ec70991_4962_1_842 r n I A C)) (ec70991_4962_1_763 r n I A C ec70991_4962_1_186 (ec70991_4962_1_36 r) (ec70991_4962_1_651 r I A C) (ec70991_4962_1_838 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_921 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_4962_1_556) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_556 Bool.false (nat_lit 127) (ec70991_4962_1_916 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_923 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_504 ec70991_4962_1_266) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_713 r n I A C ec70991_4962_1_155 ec70991_4962_1_53 ec70991_4962_1_504 ec70991_4962_1_266 (ec70991_4962_1_706 r n I A C ec70991_4962_1_77 ec70991_4962_1_47 ec70991_4962_1_319 ec70991_4962_1_342 (ec70991_4962_1_708 r n I A C ec70991_4962_1_50 ec70991_4962_1_292 (nat_lit 1) (ec70991_4962_1_696 r n I A C ec70991_4962_1_67 ec70991_4962_1_50 ec70991_4962_1_224 (ec70991_4962_1_825 r n I A C))) (ec70991_4962_1_696 r n I A C ec70991_4962_1_119 ec70991_4962_1_47 (ec70991_4962_1_460 I A C) (ec70991_4962_1_817 r n I A C))) (ec70991_4962_1_699 r n I A C (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13200)) (ec70991_4962_1_832 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_924 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_504 ec70991_4962_1_266) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_923 r n I A C ec70991_4962_1_165

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_926 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_563 ec70991_4962_1_599) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_563 ec70991_4962_1_599 Bool.false Bool.false (ec70991_4962_1_921 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_927 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (ec70991_4962_1_346 r I A C) ec70991_4962_1_406 → @Eq.{1} Real (ec70991_4962_1_346 r I A C) (ec70991_4962_1_307 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_567 ec70991_4962_1_406) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_768 r n I A C (ec70991_4962_1_307 r I A C) (ec70991_4962_1_346 r I A C) ec70991_4962_1_567 ec70991_4962_1_406 (ec70991_4962_1_920 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_928 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_50 ec70991_4962_1_229 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_410 ec70991_4962_1_381) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C ec70991_4962_1_229 ec70991_4962_1_50 ec70991_4962_1_410 ec70991_4962_1_381 (ec70991_4962_1_844 r n I ec_h0 A C) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_101 ec70991_4962_1_50 ec70991_4962_1_362 (ec70991_4962_1_847 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_929 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_477 ec70991_4962_1_591) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_914 r n I A C ((ec70991_4962_1_285 r I A C).2.2.2.2.2.2.2.2.2.2.1 (ec70991_4962_1_792 r n I ec_h0 A ec_h1 C h))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_930 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_410 ec70991_4962_1_381) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_928 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_931 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_573) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_709 r n I A C ec70991_4962_1_573 Bool.false (nat_lit 255) (ec70991_4962_1_924 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_932 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_326 ec70991_4962_1_506) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_326 ec70991_4962_1_506 Bool.true Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_300 Bool.true (nat_lit 721) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_698 r n I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_4962_1_698 r n I A C)) (ec70991_4962_1_699 r n I A C ec70991_4962_1_9 ec70991_4962_1_74 ec70991_4962_1_126 (ec70991_4962_1_830 r n I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70991_4962_1_709 r n I A C ec70991_4962_1_498 Bool.false (nat_lit 721) (ec70991_4962_1_713 r n I A C ec70991_4962_1_74 ec70991_4962_1_229 ec70991_4962_1_287 ec70991_4962_1_364 (ec70991_4962_1_696 r n I A C ec70991_4962_1_9 ec70991_4962_1_74 ec70991_4962_1_126 (ec70991_4962_1_830 r n I A C)) (ec70991_4962_1_815 r n I A C) ec70991_4962_1_325))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_934 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_4962_1_249 ec70991_4962_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_431 ec70991_4962_1_414) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_750 r n I ec_h0 A C ec70991_4962_1_249 ec70991_4962_1_84 ec70991_4962_1_431 ec70991_4962_1_414 (ec70991_4962_1_749 r n I ec_h0 A C ec70991_4962_1_229 ec70991_4962_1_410 (nat_lit 594) (ec70991_4962_1_844 r n I ec_h0 A C)) (ec70991_4962_1_753 r n I ec_h0 A C ec70991_4962_1_47 ec70991_4962_1_390 (nat_lit 256) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_114 ec70991_4962_1_47 ec70991_4962_1_458 (ec70991_4962_1_843 r n I ec_h0 A C)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_935 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_543) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_543 Bool.false (nat_lit 255) (ec70991_4962_1_930 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_936 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_431 ec70991_4962_1_414) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_934 r n I ec_h0 A C ec70991_4962_1_167

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_937 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_643) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_643 Bool.false (nat_lit 255) (ec70991_4962_1_929 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_938 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_4962_1_77 ec70991_4962_1_47)) (Nat.add ec70991_4962_1_395 ec70991_4962_1_399) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_752 r n I ec_h0 A C ec70991_4962_1_77 ec70991_4962_1_47 ec70991_4962_1_395 ec70991_4962_1_399 (ec70991_4962_1_749 r n I ec_h0 A C ec70991_4962_1_50 ec70991_4962_1_372 (nat_lit 1) (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_101 ec70991_4962_1_50 ec70991_4962_1_362 (ec70991_4962_1_847 r n I ec_h0 A C))) (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_114 ec70991_4962_1_47 ec70991_4962_1_458 (ec70991_4962_1_843 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_939 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) ec70991_4962_1_680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_588 ec70991_4962_1_680) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_588 ec70991_4962_1_680 Bool.true Bool.false (ec70991_4962_1_932 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_940 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_561 ec70991_4962_1_613) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_561 ec70991_4962_1_613 Bool.false Bool.false (ec70991_4962_1_936 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_941 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_666 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_553 ec70991_4962_1_666) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_553 ec70991_4962_1_666 Bool.false Bool.false (ec70991_4962_1_935 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_942 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_229 ec70991_4962_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_311 ec70991_4962_1_409) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C ec70991_4962_1_74 ec70991_4962_1_229 ec70991_4962_1_311 ec70991_4962_1_409 (ec70991_4962_1_745 r n I ec_h0 A C (nat_lit 1) ec70991_4962_1_74 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17040)) (ec70991_4962_1_854 r n I ec_h0 A C)) (ec70991_4962_1_845 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_943 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_311 ec70991_4962_1_409) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_942 r n I ec_h0 A C ec70991_4962_1_325

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_944 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_53 ec70991_4962_1_329 → @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_541 ec70991_4962_1_329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_756 r n I ec_h0 A C ec70991_4962_1_155 ec70991_4962_1_53 ec70991_4962_1_541 ec70991_4962_1_329 (ec70991_4962_1_938 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_945 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_461 ec70991_4962_1_601) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_917 r n I A C ((ec70991_4962_1_359 r n I A C).2.2.2.2.2.2.2.2.2.2.1 ((ec70991_4962_1_359 r n I A C).1 (ec70991_4962_1_787 r n I ec_h0 A ec_h1 C h) (ec70991_4962_1_792 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_946 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 593)) ec70991_4962_1_521) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_521 Bool.false (nat_lit 593) (ec70991_4962_1_943 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_948 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_644) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_644 Bool.false (nat_lit 255) (ec70991_4962_1_945 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_952 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_520 ec70991_4962_1_627) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_520 ec70991_4962_1_627 Bool.false Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_511 Bool.false (nat_lit 255) (ec70991_4962_1_714 r n I A C (ec70991_4962_1_29 n) (ec70991_4962_1_137 I A C) ec70991_4962_1_374 ec70991_4962_1_317 (ec70991_4962_1_696 r n I A C ec70991_4962_1_171 (ec70991_4962_1_29 n) (ec70991_4962_1_586 I A C) (ec70991_4962_1_806 r n I A C)) (ec70991_4962_1_699 r n I A C ec70991_4962_1_95 (ec70991_4962_1_137 I A C) ec70991_4962_1_313 (ec70991_4962_1_821 r n I A C)) (ec70991_4962_1_790 r n I ec_h0 A ec_h1 C h))) (ec70991_4962_1_709 r n I A C ec70991_4962_1_625 Bool.false (nat_lit 63) (ec70991_4962_1_713 r n I A C (ec70991_4962_1_307 r I A C) (ec70991_4962_1_346 r I A C) ec70991_4962_1_568 ec70991_4962_1_394 (ec70991_4962_1_706 r n I A C (ec70991_4962_1_272 I A C) (ec70991_4962_1_36 r) ec70991_4962_1_437 ec70991_4962_1_450 (ec70991_4962_1_696 r n I A C ec70991_4962_1_217 (ec70991_4962_1_272 I A C) (ec70991_4962_1_670 r n I A C) (ec70991_4962_1_783 r n I A C)) (ec70991_4962_1_696 r n I A C ec70991_4962_1_231 (ec70991_4962_1_36 r) (ec70991_4962_1_684 r n I A C) (ec70991_4962_1_703 r n I A C))) (ec70991_4962_1_699 r n I A C ec70991_4962_1_190 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_619 n I A C) (ec70991_4962_1_801 r n I A C)) (ec70991_4962_1_794 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_953 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_509 ec70991_4962_1_523) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_509 ec70991_4962_1_523 Bool.false Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_505 Bool.false (nat_lit 255) (ec70991_4962_1_713 r n I A C ec70991_4962_1_229 ec70991_4962_1_50 ec70991_4962_1_353 ec70991_4962_1_296 (ec70991_4962_1_816 r n I A C) (ec70991_4962_1_699 r n I A C ec70991_4962_1_67 ec70991_4962_1_50 ec70991_4962_1_224 (ec70991_4962_1_825 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec70991_4962_1_714 r n I A C ec70991_4962_1_249 ec70991_4962_1_84 ec70991_4962_1_379 ec70991_4962_1_351 (ec70991_4962_1_708 r n I A C ec70991_4962_1_229 ec70991_4962_1_353 (nat_lit 594) (ec70991_4962_1_816 r n I A C)) (ec70991_4962_1_718 r n I A C ec70991_4962_1_47 ec70991_4962_1_335 (nat_lit 256) (ec70991_4962_1_699 r n I A C ec70991_4962_1_119 ec70991_4962_1_47 (ec70991_4962_1_460 I A C) (ec70991_4962_1_817 r n I A C))) ec70991_4962_1_167)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_954 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_590 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_530 ec70991_4962_1_590) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_530 ec70991_4962_1_590 Bool.false Bool.false (ec70991_4962_1_946 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_956 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_346 r I A C) (ec70991_4962_1_307 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_576 ec70991_4962_1_438) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_898 r n I ec_h0 A C (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_169 (ec70991_4962_1_346 r I A C) ec70991_4962_1_585 (ec70991_4962_1_837 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_957 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_648 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_647 ec70991_4962_1_648) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_647 ec70991_4962_1_648 Bool.false Bool.false (ec70991_4962_1_948 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_959 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) ec70991_4962_1_693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_636 ec70991_4962_1_693) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_636 ec70991_4962_1_693 Bool.false Bool.false (ec70991_4962_1_953 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_962 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17040) ec70991_4962_1_294 (Nat.add (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_4962_1_303 ec70991_4962_1_169) (Nat.add ec70991_4962_1_481 ec70991_4962_1_433))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_909 r n I ec_h0 A C (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_169 (ec70991_4962_1_346 r I A C) ec70991_4962_1_585 (ec70991_4962_1_837 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_963 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17040) ec70991_4962_1_294 (Nat.add (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (Nat.mul (Nat.succ (nat_lit 127)) (Nat.add (ec70991_4962_1_303 ec70991_4962_1_169) (Nat.add ec70991_4962_1_481 ec70991_4962_1_433))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_962 r n I ec_h0 A C (nat_lit 127)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_964 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17040) ec70991_4962_1_294 (ec70991_4962_1_740 r n I ec_h0 A C)) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_963 r n I ec_h0 A C (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_965 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_526) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_526 Bool.false (nat_lit 255) (ec70991_4962_1_961 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_966 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_4962_1_249 ec70991_4962_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_411 ec70991_4962_1_400) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_769 r n I A C ec70991_4962_1_249 ec70991_4962_1_84 ec70991_4962_1_411 ec70991_4962_1_400 (ec70991_4962_1_767 r n I A C ec70991_4962_1_229 ec70991_4962_1_397 (nat_lit 594) (ec70991_4962_1_851 r n I A C)) (ec70991_4962_1_765 r n I A C ec70991_4962_1_47 ec70991_4962_1_368 (nat_lit 256) (ec70991_4962_1_764 r n I A C ec70991_4962_1_100 ec70991_4962_1_47 ec70991_4962_1_320 (ec70991_4962_1_853 r n I A C)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_967 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_411 ec70991_4962_1_400) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_966 r n I A C ec70991_4962_1_167

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_968 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_576 ec70991_4962_1_438) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_956 r n I ec_h0 A C (ec70991_4962_1_794 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_973 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_549 ec70991_4962_1_612) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_549 ec70991_4962_1_612 Bool.false Bool.false (ec70991_4962_1_967 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_974 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_4962_1_632) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_632 Bool.false (nat_lit 127) (ec70991_4962_1_968 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_975 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_665 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_538 ec70991_4962_1_665) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_538 ec70991_4962_1_665 Bool.false Bool.false (ec70991_4962_1_965 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_978 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_633 ec70991_4962_1_652) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_633 ec70991_4962_1_652 Bool.false Bool.false (ec70991_4962_1_974 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_979 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_365 ec70991_4962_1_404) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_886 r n I ec_h0 A C (ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_373 Bool.false (nat_lit 127) (ec70991_4962_1_756 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_111 (nat_lit 0) ec70991_4962_1_350 (ec70991_4962_1_751 r n I ec_h0 A C) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_60 ec70991_4962_1_111 ec70991_4962_1_222 (ec70991_4962_1_848 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_980 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_4962_1_346 r I A C) (ec70991_4962_1_307 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_567 ec70991_4962_1_406) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_927 r n I A C (ec70991_4962_1_764 r n I A C ec70991_4962_1_149 (ec70991_4962_1_346 r I A C) ec70991_4962_1_529 (ec70991_4962_1_846 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_982 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_561 ec70991_4962_1_613) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_940 r n I ec_h0 A C (ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_605 Bool.false (nat_lit 255) (ec70991_4962_1_750 r n I ec_h0 A C ec70991_4962_1_235 (ec70991_4962_1_29 n) ec70991_4962_1_490 ec70991_4962_1_472 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_283 ec70991_4962_1_235 (ec70991_4962_1_736 r n I ec_h0 A C) (ec70991_4962_1_746 r n I ec_h0 A C)) (ec70991_4962_1_818 r n I ec_h0 A C) (ec70991_4962_1_788 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_983 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_513 ec70991_4962_1_578) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_513 ec70991_4962_1_578 Bool.false Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_507 Bool.false (nat_lit 255) (ec70991_4962_1_713 r n I A C ec70991_4962_1_53 ec70991_4962_1_235 ec70991_4962_1_261 ec70991_4962_1_407 (ec70991_4962_1_696 r n I A C (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13200)) (ec70991_4962_1_832 r n I A C)) (ec70991_4962_1_699 r n I A C ec70991_4962_1_203 ec70991_4962_1_235 (ec70991_4962_1_654 r n I A C) (ec70991_4962_1_796 r n I A C)) ec70991_4962_1_270)) (ec70991_4962_1_931 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_984 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_567 ec70991_4962_1_406) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_980 r n I A C (ec70991_4962_1_794 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_986 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_626) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_773 r n I A C ec70991_4962_1_626 Bool.false (nat_lit 255) (ec70991_4962_1_984 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_987 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_563 ec70991_4962_1_599) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_926 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_592 Bool.false (nat_lit 511) (ec70991_4962_1_750 r n I ec_h0 A C (ec70991_4962_1_29 n) (ec70991_4962_1_137 I A C) ec70991_4962_1_469 ec70991_4962_1_459 (ec70991_4962_1_745 r n I ec_h0 A C ec70991_4962_1_228 (ec70991_4962_1_29 n) (ec70991_4962_1_679 r I A C) (ec70991_4962_1_809 r n I ec_h0 A C)) (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_218 (ec70991_4962_1_137 I A C) (ec70991_4962_1_672 r I A C) (ec70991_4962_1_819 r n I ec_h0 A C)) (ec70991_4962_1_790 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_988 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_551 ec70991_4962_1_668) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_551 ec70991_4962_1_668 Bool.false Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_540 Bool.false (nat_lit 255) (ec70991_4962_1_714 r n I A C ec70991_4962_1_235 (ec70991_4962_1_29 n) ec70991_4962_1_416 ec70991_4962_1_378 (ec70991_4962_1_696 r n I A C ec70991_4962_1_203 ec70991_4962_1_235 (ec70991_4962_1_654 r n I A C) (ec70991_4962_1_796 r n I A C)) (ec70991_4962_1_699 r n I A C ec70991_4962_1_171 (ec70991_4962_1_29 n) (ec70991_4962_1_586 I A C) (ec70991_4962_1_806 r n I A C)) (ec70991_4962_1_788 r n I ec_h0 A ec_h1 C h))) (ec70991_4962_1_952 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_989 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_541 ec70991_4962_1_329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_944 r n I ec_h0 A C (ec70991_4962_1_748 r n I ec_h0 A C ec70991_4962_1_2 ec70991_4962_1_53 ec70991_4962_1_151 (ec70991_4962_1_850 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_990 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_541 ec70991_4962_1_329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_989 r n I ec_h0 A C ec70991_4962_1_165

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_993 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_4962_1_614) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_754 r n I ec_h0 A C ec70991_4962_1_614 Bool.false (nat_lit 255) (ec70991_4962_1_990 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_994 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_663 ec70991_4962_1_701) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_663 ec70991_4962_1_701 Bool.false Bool.false (ec70991_4962_1_987 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_998 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_549 ec70991_4962_1_612) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_973 r n I A C (ec70991_4962_1_773 r n I A C ec70991_4962_1_607 Bool.false (nat_lit 255) (ec70991_4962_1_769 r n I A C ec70991_4962_1_235 (ec70991_4962_1_29 n) ec70991_4962_1_491 ec70991_4962_1_473 (ec70991_4962_1_763 r n I A C ec70991_4962_1_280 ec70991_4962_1_235 (ec70991_4962_1_742 r n I A C) (ec70991_4962_1_762 r n I A C)) (ec70991_4962_1_826 r n I A C) (ec70991_4962_1_788 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1000 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_530 ec70991_4962_1_590) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_954 r n I ec_h0 A C (ec70991_4962_1_895 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1001 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_671 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_658 ec70991_4962_1_671) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_658 ec70991_4962_1_671 Bool.false Bool.false (ec70991_4962_1_1000 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1006 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_548 ec70991_4962_1_653) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_548 ec70991_4962_1_653 Bool.false Bool.false (ec70991_4962_1_709 r n I A C ec70991_4962_1_532 Bool.false (nat_lit 63) (ec70991_4962_1_713 r n I A C (ec70991_4962_1_158 I A C) (ec70991_4962_1_272 I A C) ec70991_4962_1_333 ec70991_4962_1_434 (ec70991_4962_1_708 r n I A C (ec70991_4962_1_137 I A C) ec70991_4962_1_312 (nat_lit 4) (ec70991_4962_1_696 r n I A C ec70991_4962_1_95 (ec70991_4962_1_137 I A C) ec70991_4962_1_313 (ec70991_4962_1_821 r n I A C))) (ec70991_4962_1_699 r n I A C ec70991_4962_1_217 (ec70991_4962_1_272 I A C) (ec70991_4962_1_670 r n I A C) (ec70991_4962_1_783 r n I A C)) (ec70991_4962_1_210 I A C))) (ec70991_4962_1_983 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1007 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_633 ec70991_4962_1_652) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_978 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_893 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1008 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_609 ec70991_4962_1_534) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_901 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_979 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1010 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_647 ec70991_4962_1_648) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_957 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_937 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1011 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_661 ec70991_4962_1_739) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_661 ec70991_4962_1_739 Bool.true Bool.false (ec70991_4962_1_1008 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1013 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_579 ec70991_4962_1_618) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_899 r n I ec_h0 A C (ec70991_4962_1_993 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1014 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_597 ec70991_4962_1_630) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_912 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_986 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1015 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_677 ec70991_4962_1_722) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_677 ec70991_4962_1_722 Bool.false Bool.false (ec70991_4962_1_1014 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1016 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_553 ec70991_4962_1_666) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_941 r n I ec_h0 A C (ec70991_4962_1_982 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1017 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_774 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_690 ec70991_4962_1_774) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_690 ec70991_4962_1_774 Bool.false Bool.false (ec70991_4962_1_1016 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1018 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_636 ec70991_4962_1_693) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_959 r n I A C (ec70991_4962_1_988 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1020 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_588 ec70991_4962_1_680) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_939 r n I A C (ec70991_4962_1_1006 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1021 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_538 ec70991_4962_1_665) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_975 r n I A C (ec70991_4962_1_998 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1022 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) ec70991_4962_1_758 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_737 ec70991_4962_1_758) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_717 r n I A C ec70991_4962_1_737 ec70991_4962_1_758 Bool.true Bool.false (ec70991_4962_1_1020 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1023 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) ec70991_4962_1_775 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_687 ec70991_4962_1_775) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_766 r n I A C ec70991_4962_1_687 ec70991_4962_1_775 Bool.false Bool.false (ec70991_4962_1_1021 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1025 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_663 ec70991_4962_1_701) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_994 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1007 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1028 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_658 ec70991_4962_1_671) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_1001 r n I ec_h0 A C (ec70991_4962_1_1013 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1030 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_677 ec70991_4962_1_722) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1015 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1010 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1031 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_698 r n I A C) (Nat.add ec70991_4962_1_737 ec70991_4962_1_758) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1022 r n I A C (ec70991_4962_1_1018 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1032 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_690 ec70991_4962_1_774) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1017 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1025 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1033 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_281 r) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13200) ec70991_4962_1_248 (ec70991_4962_1_689 r n I A C) (Nat.add ec70991_4962_1_737 ec70991_4962_1_758) (ec70991_4962_1_281 r) (ec70991_4962_1_346 r I A C) (Nat.add ec70991_4962_1_441 ec70991_4962_1_380) (ec70991_4962_1_255 ec70991_4962_1_190) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_4962_1_698 r n I A C) (ec70991_4962_1_36 r) ec70991_4962_1_243 ec70991_4962_1_441 ec70991_4962_1_380 (ec70991_4962_1_699 r n I A C ec70991_4962_1_231 (ec70991_4962_1_36 r) (ec70991_4962_1_684 r n I A C) (ec70991_4962_1_703 r n I A C)) (ec70991_4962_1_718 r n I A C ec70991_4962_1_229 ec70991_4962_1_364 (nat_lit 2) (ec70991_4962_1_815 r n I A C))) (ec70991_4962_1_696 r n I A C ec70991_4962_1_190 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_619 n I A C) (ec70991_4962_1_801 r n I A C)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec70991_4962_1_1031 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1034 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_661 ec70991_4962_1_739) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1011 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1028 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1035 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_4962_1_324 r I A C) (ec70991_4962_1_33 r) → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_4962_1_324 r I A C) (ec70991_4962_1_33 r)) (ec70991_4962_1_346 r I A C) (ec70991_4962_1_281 r) (ec70991_4962_1_382 r I A C r (ec70991_4962_1_793 r n I ec_h0 A ec_h1 C h)) (ec70991_4962_1_1033 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1036 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_33 r) (ec70991_4962_1_324 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_332 r I A C (ec70991_4962_1_33 r) (ec70991_4962_1_1035 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1037 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) ec70991_4962_1_781 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_755 r n I ec_h0 A C ec70991_4962_1_777 ec70991_4962_1_781 Bool.true Bool.false (ec70991_4962_1_1034 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1038 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add ec70991_4962_1_297 ec70991_4962_1_293) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_711 r n I ec_h0 A C (ec70991_4962_1_33 r) (ec70991_4962_1_324 r I A C) ec70991_4962_1_297 ec70991_4962_1_293 (ec70991_4962_1_712 r n I ec_h0 A C r ec70991_4962_1_288 (nat_lit 4) (ec70991_4962_1_695 r n I ec_h0 A C ec70991_4962_1_122 r (ec70991_4962_1_569 r n I ec_h0 A C) (ec70991_4962_1_800 r n I ec_h0 A C))) (ec70991_4962_1_799 r n I ec_h0 A C) (ec70991_4962_1_1036 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1040 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_687 ec70991_4962_1_775) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1023 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1030 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1046 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_744 r n I ec_h0 A C) (Nat.add ec70991_4962_1_777 ec70991_4962_1_781) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_1037 r n I ec_h0 A ec_h1 C h (ec70991_4962_1_1032 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1047 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_346 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_964 r n I ec_h0 A C (ec70991_4962_1_1046 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1048 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_4962_1_324 r I A C) (ec70991_4962_1_193 n I ec_h0) → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_4962_1_324 r I A C) (ec70991_4962_1_193 n I ec_h0)) (ec70991_4962_1_346 r I A C) (ec70991_4962_1_403 n I ec_h0) (ec70991_4962_1_382 r I A C (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_793 r n I ec_h0 A ec_h1 C h)) (ec70991_4962_1_1047 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1049 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (ec70991_4962_1_193 n I ec_h0) (ec70991_4962_1_324 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_332 r I A C (ec70991_4962_1_193 n I ec_h0) (ec70991_4962_1_1048 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1050 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add ec70991_4962_1_246 ec70991_4962_1_293) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_711 r n I ec_h0 A C (ec70991_4962_1_193 n I ec_h0) (ec70991_4962_1_324 r I A C) ec70991_4962_1_246 ec70991_4962_1_293 (ec70991_4962_1_712 r n I ec_h0 A C (ec70991_4962_1_182 n I ec_h0) ec70991_4962_1_236 (nat_lit 4) (ec70991_4962_1_695 r n I ec_h0 A C ec70991_4962_1_45 (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_442 r n I A C) (ec70991_4962_1_811 r n I ec_h0 A C))) (ec70991_4962_1_799 r n I ec_h0 A C) (ec70991_4962_1_1049 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1051 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add ec70991_4962_1_547 ec70991_4962_1_476) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_715 r n I ec_h0 A C ec70991_4962_1_547 ec70991_4962_1_476 Bool.false Bool.true (ec70991_4962_1_710 r n I ec_h0 A C ec70991_4962_1_536 Bool.false (nat_lit 3) (ec70991_4962_1_707 r n I ec_h0 A C (ec70991_4962_1_118 r n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add r n) ec70991_4962_1_239 ec70991_4962_1_483 (ec70991_4962_1_695 r n I ec_h0 A C ec70991_4962_1_64 (ec70991_4962_1_118 r n) (ec70991_4962_1_501 r n I ec_h0 A C) (ec70991_4962_1_807 r n I ec_h0 A C)) (ec70991_4962_1_716 r n I ec_h0 A C r n ec70991_4962_1_278 ec70991_4962_1_264 (ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_122 r (ec70991_4962_1_569 r n I ec_h0 A C) (ec70991_4962_1_800 r n I ec_h0 A C)) (ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_94 n (ec70991_4962_1_546 r n I ec_h0 A C) (ec70991_4962_1_804 r n I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule r n))) (ec70991_4962_1_1050 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1052 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) ec70991_4962_1_620 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add ec70991_4962_1_629 ec70991_4962_1_620) (Bool.or Bool.true Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_715 r n I ec_h0 A C ec70991_4962_1_629 ec70991_4962_1_620 Bool.true Bool.true (ec70991_4962_1_1051 r n I ec_h0 A ec_h1 C h)

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PresentingProjectiveMaps
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presenting maps to projective space

On an affine patch, every morphism to projective space can be presented
by local polynomial tuples on principal opens. Correctness of the
coordinates on every stalk determines the morphism on such an open.
For validity of the resulting recipe it suffices to check field points.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

section
variable (a : Patch π) (α : K) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι)

def LocalLaw.domain (l : LocalLaw n) : X.Opens :=
  a.outside α l.q

end

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_Separated
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A few basic facts for uniqueness of extensions. -/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

-- cf. Transcendence.Geo.Deligne.Density (dominant_sp_map)
lemma dominant_Sp (f : A →+* B) (hf : Function.Injective f) : IsDominant (Sp.map f) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma pt_unique [X.IsSeparated] [_root_.IsReduced A] {x y : X.pt A}
    (f : A →+* B) (hf : Function.Injective f) (h : x.map f = y.map f) :
    x = y :=
  have := dominant_Sp f hf
  Scheme.pt.ext (ext_of_isDominant (Sp.map f) (congrArg Scheme.pt.hom h))

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Counting_ContactIndicator
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic properties of the contact indicator. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

/-- Valuation subring at a finite place. -/
abbrev finRing (w : FinPlace F) : ValuationSubring F := (w.valuation F).valuationSubring

lemma mem_finRing (w : FinPlace F) (a : F) :
    a ∈ finRing w ↔ w.abv a ≤ 1 :=
  (w.abv_le_one_iff _).symm

namespace ReductionModel

variable (M : ReductionModel π) (D : Set X) (x : X.pt F)

omit [NumberField F] in
lemma base_j (a : countingBase M.S) :
    (M.model.pt (M.j.pt x)).toRingHom a = (π.pt x).toRingHom a := by
  rw [← Scheme.pt.pt_comp, M.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
  rfl

end ReductionModel

end OAI.NumberTheory.Vojta.Geometry
end
end
end


