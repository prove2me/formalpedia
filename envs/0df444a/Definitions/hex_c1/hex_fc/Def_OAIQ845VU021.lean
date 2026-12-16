-- Prove2me | Definitions.hex_c1.hex_fc.Def_OAIQ845VU021
-- name    : OAIQ845VU021
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T06:33:25.326239+00:00
-- url     : https://prove2.me/theorems/c1fcdf39-53fb-525c-9811-b269521fd9ae
-- title:
--   Definitions bundle OAIQ845VU021 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1047 declarations of OpenAI's Lean: 1046 definitions and 1 theorem. The definitions and types are `ec65329_4070_1_127`, `ec65329_4070_1_129`, `ec65329_4070_1_130`, `ec65329_4070_1_132`, `ec65329_4070_1_133`, `ec65329_4070_1_134`, `ec65329_4070_1_135`, `ec65329_4070_1_136`, `ec65329_4070_1_137`, `ec65329_4070_1_138`, `ec65329_4070_1_140`, `ec65329_4070_1_141`, `ec65329_4070_1_142`, `ec65329_4070_1_143`, `ec65329_4070_1_144`, `ec65329_4070_1_145`, `ec65329_4070_1_147`, `ec65329_4070_1_148`, `ec65329_4070_1_149`, `ec65329_4070_1_150`, `ec65329_4070_1_151`, `ec65329_4070_1_152`, `ec65329_4070_1_153`, `ec65329_4070_1_154`, `ec65329_4070_1_155`, `ec65329_4070_1_156`, `ec65329_4070_1_157`, `ec65329_4070_1_158`, `ec65329_4070_1_159`, `ec65329_4070_1_160`, `ec65329_4070_1_161`, `ec65329_4070_1_164`, `ec65329_4070_1_165`, `ec65329_4070_1_166`, `ec65329_4070_1_167`, `ec65329_4070_1_168`, `ec65329_4070_1_169`, `ec65329_4070_1_170`, `ec65329_4070_1_172`, `ec65329_4070_1_173` and 1006 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Geo_Cx_Tower`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Cx/Tower.lean), [`Vojta_Unbounded_LinearForms_Encoding_Existence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Encoding/Existence.lean).
--
--   **Imports.** It imports the bundles `OAIQ845VU019` and `OAIQ845VU020` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ845VU022`; the statements `ec65329_4070_1_184_s845`, `ec65329_4070_1_192_s845`, `ec65329_4070_1_394_s845`, `ec65329_4070_1_526_s845`, `ec65329_4070_1_541_s845`, `ec65329_4070_1_550_s845`, `ec65329_4070_1_551_s845`, `ec65329_4070_1_552_s845`, `ec65329_4070_1_642_s845`, `ec65329_4070_1_714_s845`, `ec65329_4070_1_791_s845`, `ec65329_4070_1_796_s845`, `ec65329_4070_1_797_s845`, `ec65329_4070_1_799_s845`, `ec65329_4070_1_804_s845`, `ec65329_4070_1_851_s845`, `ec65329_4070_1_858_s845`, `ec65329_4070_1_859_s845`, `ec65329_4070_1_860_s845`, `ec65329_4070_1_874_s845`, `ec65329_4070_1_879_s845`, `ec65329_4298_1_44_s845`, `ec65329_4298_1_70_s845` and `ec65329_4298_1_72_s845`; the proofs of `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845`, `ec65329_4070_1_184_s845`, `ec65329_4070_1_192_s845`, `ec65329_4070_1_394_s845`, `ec65329_4070_1_526_s845`, `ec65329_4070_1_541_s845`, `ec65329_4070_1_550_s845`, `ec65329_4070_1_551_s845`, `ec65329_4070_1_552_s845`, `ec65329_4070_1_642_s845`, `ec65329_4070_1_714_s845`, `ec65329_4070_1_791_s845`, `ec65329_4070_1_796_s845`, `ec65329_4070_1_797_s845`, `ec65329_4070_1_799_s845`, `ec65329_4070_1_804_s845`, `ec65329_4070_1_851_s845`, `ec65329_4070_1_858_s845`, `ec65329_4070_1_859_s845`, `ec65329_4070_1_860_s845`, `ec65329_4070_1_874_s845`, `ec65329_4070_1_879_s845`, `ec65329_4298_1_44_s845`, `ec65329_4298_1_70_s845` and `ec65329_4298_1_72_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_2b.hex_29.Def_OAIQ845VU019
import Definitions.hex_cf.hex_4a.Def_OAIQ845VU020

section
-- module Solutions.OAIQ845VU.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

/-! ## Total -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[simp] lemma eval_zero_d (h : i+1=j) (x : T.tot.E i) :
    eval 0 (T.tot.d h x) = (X 0).d (by 
                                         exact (by rename_i ec_h0 ec_h1; exact (@id (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@Decidable.byContradiction (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) (Int.instDecidableEq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) fun (a : Not (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) False (@Int.lt_or_gt_of_ne (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) a) (fun (h₁ : @LT.lt Int Int.instLTInt
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr i
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.nil Int)))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0))))) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Nat.cast Int instNatCastInt
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.nil Int)))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))
    (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.nil Int)))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.nil Int)))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.nil Int))))))))))))))) (eval 0 x) := by simp [tot_d]

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

variable {ℓ s : ℕ}

@[reducible] noncomputable def _root_.ec65329_4070_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_36

@[reducible] noncomputable def _root_.ec65329_4070_1_72 :
    Nat :=
  ec65329_4070_1_61 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_37

@[reducible] noncomputable def _root_.ec65329_4070_1_82 :
    Nat :=
  ec65329_4070_1_60 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_80

@[reducible] noncomputable def _root_.ec65329_4070_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_78

@[reducible] noncomputable def _root_.ec65329_4070_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_68

@[reducible] noncomputable def _root_.ec65329_4070_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) ec65329_4070_1_71

@[reducible] noncomputable def _root_.ec65329_4070_1_129 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_72

@[reducible] noncomputable def _root_.ec65329_4070_1_130 :
    Nat :=
  ec65329_4070_1_106 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_77

@[reducible] noncomputable def _root_.ec65329_4070_1_133 :
    Nat :=
  ec65329_4070_1_104 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_134 :
    Nat :=
  ec65329_4070_1_61 ec65329_4070_1_4

@[reducible] noncomputable def _root_.ec65329_4070_1_135 :
    Nat :=
  ec65329_4070_1_102 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_136 :
    Nat :=
  ec65329_4070_1_109 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_137 :
    Nat :=
  ec65329_4070_1_91 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_138 :
    Nat :=
  ec65329_4070_1_96 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_140 :
    Nat :=
  ec65329_4070_1_99 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_4070_1_69

@[reducible] noncomputable def _root_.ec65329_4070_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_141

@[reducible] noncomputable def _root_.ec65329_4070_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_117

@[reducible] noncomputable def _root_.ec65329_4070_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_117

@[reducible] noncomputable def _root_.ec65329_4070_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_127

@[reducible] noncomputable def _root_.ec65329_4070_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_141

@[reducible] noncomputable def _root_.ec65329_4070_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_127

@[reducible] noncomputable def _root_.ec65329_4070_1_149 :
    Nat :=
  ec65329_4070_1_102 ec65329_4070_1_22

@[reducible] noncomputable def _root_.ec65329_4070_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000))

@[reducible] noncomputable def _root_.ec65329_4070_1_151 :
    Nat :=
  ec65329_4070_1_147 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def _root_.ec65329_4070_1_153 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_136

@[reducible] noncomputable def _root_.ec65329_4070_1_154 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_121

@[reducible] noncomputable def _root_.ec65329_4070_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 659707206041600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 659707206041600))

@[reducible] noncomputable def _root_.ec65329_4070_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5629793052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5629793052))

@[reducible] noncomputable def _root_.ec65329_4070_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888))

@[reducible] noncomputable def _root_.ec65329_4070_1_158 :
    Nat :=
  ec65329_4070_1_91 ec65329_4070_1_22

@[reducible] noncomputable def _root_.ec65329_4070_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_122

@[reducible] noncomputable def _root_.ec65329_4070_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740))

@[reducible] noncomputable def _root_.ec65329_4070_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def _root_.ec65329_4070_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544))

@[reducible] noncomputable def _root_.ec65329_4070_1_165 :
    Nat :=
  ec65329_4070_1_142 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec65329_4070_1_167 :
    Nat :=
  ec65329_4070_1_88 ec65329_4070_1_11

@[reducible] noncomputable def _root_.ec65329_4070_1_168 :
    Nat :=
  ec65329_4070_1_145 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1714636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1714636))

@[reducible] noncomputable def _root_.ec65329_4070_1_170 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_140

@[reducible] noncomputable def _root_.ec65329_4070_1_172 :
    Nat :=
  ec65329_4070_1_143 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_173 :
    Nat :=
  ec65329_4070_1_104 ec65329_4070_1_6

@[reducible] noncomputable def _root_.ec65329_4070_1_174 :
    Nat :=
  ec65329_4070_1_148 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_175 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_137

@[reducible] noncomputable def _root_.ec65329_4070_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600))

@[reducible] noncomputable def _root_.ec65329_4070_1_177 :
    Nat :=
  ec65329_4070_1_144 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_118

@[reducible] noncomputable def _root_.ec65329_4070_1_179 :
    Nat :=
  ec65329_4070_1_92 ec65329_4070_1_6

@[reducible] noncomputable def _root_.ec65329_4070_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_132

@[reducible] noncomputable def _root_.ec65329_4070_1_181 :
    Nat :=
  ec65329_4070_1_105 ec65329_4070_1_19

@[reducible] noncomputable def _root_.ec65329_4070_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec65329_4070_1_183 :
    Nat :=
  ec65329_4070_1_98 ec65329_4070_1_19

@[reducible] noncomputable def _root_.ec65329_4070_1_185 :
    Nat :=
  ec65329_4070_1_85 ec65329_4070_1_11

@[reducible] noncomputable def _root_.ec65329_4070_1_186 :
    Nat :=
  Nat.mul (nat_lit 20493) ec65329_4070_1_133

@[reducible] noncomputable def _root_.ec65329_4070_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_124

@[reducible] noncomputable def _root_.ec65329_4070_1_188 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_138

@[reducible] noncomputable def _root_.ec65329_4070_1_189 :
    Nat :=
  ec65329_4070_1_99 ec65329_4070_1_12

@[reducible] noncomputable def _root_.ec65329_4070_1_190 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_113

@[reducible] noncomputable def _root_.ec65329_4070_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460))

@[reducible] noncomputable def _root_.ec65329_4070_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2781336348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2781336348))

@[reducible] noncomputable def _root_.ec65329_4070_1_194 :
    Nat :=
  ec65329_4070_1_96 ec65329_4070_1_18

@[reducible] noncomputable def _root_.ec65329_4070_1_195 :
    Nat :=
  ec65329_4070_1_106 ec65329_4070_1_12

@[reducible] noncomputable def _root_.ec65329_4070_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_4070_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5460) ec65329_4070_1_127

@[reducible] noncomputable def _root_.ec65329_4070_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def _root_.ec65329_4070_1_198 :
    Nat :=
  ec65329_4070_1_109 ec65329_4070_1_18

@[reducible] noncomputable def _root_.ec65329_4070_1_200 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_128

@[reducible] noncomputable def _root_.ec65329_4070_1_201 :
    Nat :=
  ec65329_4070_1_3 ec65329_4070_1_129

@[reducible] noncomputable def _root_.ec65329_4070_1_206 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_185

@[reducible] noncomputable def _root_.ec65329_4070_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_178

@[reducible] noncomputable def _root_.ec65329_4070_1_208 :
    Nat :=
  ec65329_4070_1_144 ec65329_4070_1_2

@[reducible] noncomputable def _root_.ec65329_4070_1_209 :
    Nat :=
  ec65329_4070_1_85 ec65329_4070_1_52

@[reducible] noncomputable def _root_.ec65329_4070_1_210 :
    Nat :=
  ec65329_4070_1_91 ec65329_4070_1_39

@[reducible] noncomputable def _root_.ec65329_4070_1_211 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_183

@[reducible] noncomputable def _root_.ec65329_4070_1_212 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_4070_1_167

@[reducible] noncomputable def _root_.ec65329_4070_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_180

@[reducible] noncomputable def _root_.ec65329_4070_1_214 :
    Nat :=
  ec65329_4070_1_99 ec65329_4070_1_34

@[reducible] noncomputable def _root_.ec65329_4070_1_215 :
    Nat :=
  ec65329_4070_1_147 ec65329_4070_1_27

@[reducible] noncomputable def _root_.ec65329_4070_1_216 :
    Nat :=
  ec65329_4070_1_96 ec65329_4070_1_35

@[reducible] noncomputable def _root_.ec65329_4070_1_217 :
    Nat :=
  ec65329_4070_1_88 ec65329_4070_1_52

@[reducible] noncomputable def _root_.ec65329_4070_1_218 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_172

@[reducible] noncomputable def _root_.ec65329_4070_1_219 :
    Nat :=
  ec65329_4070_1_148 ec65329_4070_1_1

@[reducible] noncomputable def _root_.ec65329_4070_1_220 :
    Nat :=
  ec65329_4070_1_92 ec65329_4070_1_32

@[reducible] noncomputable def _root_.ec65329_4070_1_221 :
    Nat :=
  ec65329_4070_1_109 ec65329_4070_1_35

@[reducible] noncomputable def _root_.ec65329_4070_1_222 :
    Nat :=
  ec65329_4070_1_106 ec65329_4070_1_34

@[reducible] noncomputable def _root_.ec65329_4070_1_223 :
    Nat :=
  ec65329_4070_1_145 ec65329_4070_1_1

@[reducible] noncomputable def _root_.ec65329_4070_1_224 :
    Nat :=
  ec65329_4070_1_98 ec65329_4070_1_44

@[reducible] noncomputable def _root_.ec65329_4070_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_159

@[reducible] noncomputable def _root_.ec65329_4070_1_226 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_174

@[reducible] noncomputable def _root_.ec65329_4070_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_187

@[reducible] noncomputable def _root_.ec65329_4070_1_228 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_194

@[reducible] noncomputable def _root_.ec65329_4070_1_229 :
    Nat :=
  ec65329_4070_1_102 ec65329_4070_1_39

@[reducible] noncomputable def _root_.ec65329_4070_1_230 :
    Nat :=
  ec65329_4070_1_143 ec65329_4070_1_2

@[reducible] noncomputable def _root_.ec65329_4070_1_231 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_151

@[reducible] noncomputable def _root_.ec65329_4070_1_232 :
    Nat :=
  ec65329_4070_1_105 ec65329_4070_1_44

@[reducible] noncomputable def _root_.ec65329_4070_1_233 :
    Nat :=
  ec65329_4070_1_142 ec65329_4070_1_27

@[reducible] noncomputable def _root_.ec65329_4070_1_234 :
    Nat :=
  ec65329_4070_1_104 ec65329_4070_1_32

@[reducible] noncomputable def _root_.ec65329_4070_1_235 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_168

@[reducible] noncomputable def _root_.ec65329_4070_1_236 :
    Nat :=
  Nat.mul (nat_lit 7) ec65329_4070_1_172

@[reducible] noncomputable def _root_.ec65329_4070_1_237 :
    Nat :=
  Nat.mul (nat_lit 1173) ec65329_4070_1_177

@[reducible] noncomputable def _root_.ec65329_4070_1_238 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_189

@[reducible] noncomputable def _root_.ec65329_4070_1_239 :
    Nat :=
  Nat.mul (nat_lit 20493) ec65329_4070_1_151

@[reducible] noncomputable def _root_.ec65329_4070_1_240 :
    Nat → Nat :=
  Nat.add ec65329_4070_1_226

@[reducible] noncomputable def _root_.ec65329_4070_1_241 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_210

@[reducible] noncomputable def _root_.ec65329_4070_1_242 :
    Nat :=
  ec65329_4070_1_144 ec65329_4070_1_40

@[reducible] noncomputable def _root_.ec65329_4070_1_243 :
    Nat :=
  ec65329_4070_1_147 ec65329_4070_1_33

@[reducible] noncomputable def _root_.ec65329_4070_1_244 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_221

@[reducible] noncomputable def _root_.ec65329_4070_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_213

@[reducible] noncomputable def _root_.ec65329_4070_1_246 :
    Nat :=
  ec65329_4070_1_148 ec65329_4070_1_41

@[reducible] noncomputable def _root_.ec65329_4070_1_247 :
    Nat :=
  Nat.mul (nat_lit 12800) ec65329_4070_1_220

@[reducible] noncomputable def _root_.ec65329_4070_1_248 :
    Nat :=
  ec65329_4070_1_145 ec65329_4070_1_41

@[reducible] noncomputable def _root_.ec65329_4070_1_249 :
    Nat :=
  ec65329_4070_1_143 ec65329_4070_1_40

@[reducible] noncomputable def _root_.ec65329_4070_1_250 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_234

@[reducible] noncomputable def _root_.ec65329_4070_1_251 :
    Nat :=
  ec65329_4070_1_142 ec65329_4070_1_33

@[reducible] noncomputable def _root_.ec65329_4070_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_225

@[reducible] noncomputable def _root_.ec65329_4070_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_207

@[reducible] noncomputable def _root_.ec65329_4070_1_254 :
    Nat :=
  Nat.add ec65329_4070_1_208 (nat_lit 0)

@[reducible] noncomputable def _root_.ec65329_4070_1_255 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_229

@[reducible] noncomputable def _root_.ec65329_4070_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_227

@[reducible] noncomputable def _root_.ec65329_4070_1_257 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_4070_1_223

@[reducible] noncomputable def _root_.ec65329_4070_1_258 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_209

@[reducible] noncomputable def _root_.ec65329_4070_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81)) ec65329_4070_1_218

@[reducible] noncomputable def _root_.ec65329_4070_1_260 :
    Nat :=
  ec65329_4070_1_147 ec65329_4070_1_69

@[reducible] noncomputable def _root_.ec65329_4070_1_261 :
    Nat :=
  ec65329_4070_1_143 ec65329_4070_1_70

@[reducible] noncomputable def _root_.ec65329_4070_1_262 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_243

@[reducible] noncomputable def _root_.ec65329_4070_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_253

@[reducible] noncomputable def _root_.ec65329_4070_1_264 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_4070_1_248

@[reducible] noncomputable def _root_.ec65329_4070_1_265 :
    Nat :=
  ec65329_4070_1_145 ec65329_4070_1_71

@[reducible] noncomputable def _root_.ec65329_4070_1_266 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_248

@[reducible] noncomputable def _root_.ec65329_4070_1_267 :
    Nat :=
  ec65329_4070_1_142 ec65329_4070_1_69

@[reducible] noncomputable def _root_.ec65329_4070_1_268 :
    Nat :=
  Nat.mul (nat_lit 26) ec65329_4070_1_249

@[reducible] noncomputable def _root_.ec65329_4070_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_252

@[reducible] noncomputable def _root_.ec65329_4070_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_245

@[reducible] noncomputable def _root_.ec65329_4070_1_271 :
    Nat :=
  ec65329_4070_1_148 ec65329_4070_1_71

@[reducible] noncomputable def _root_.ec65329_4070_1_272 :
    Nat :=
  Nat.mul (nat_lit 10) ec65329_4070_1_242

@[reducible] noncomputable def _root_.ec65329_4070_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_256

@[reducible] noncomputable def _root_.ec65329_4070_1_274 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_251

@[reducible] noncomputable def _root_.ec65329_4070_1_275 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec65329_4070_1_254

@[reducible] noncomputable def _root_.ec65329_4070_1_276 :
    Nat :=
  Nat.mul (nat_lit 6400) ec65329_4070_1_267

@[reducible] noncomputable def _root_.ec65329_4070_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_269

@[reducible] noncomputable def _root_.ec65329_4070_1_278 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_265

@[reducible] noncomputable def _root_.ec65329_4070_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_263

@[reducible] noncomputable def _root_.ec65329_4070_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_273

@[reducible] noncomputable def _root_.ec65329_4070_1_281 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_4070_1_261

@[reducible] noncomputable def _root_.ec65329_4070_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_270

@[reducible] noncomputable def _root_.ec65329_4070_1_284 :
    Nat :=
  Nat.add ec65329_4070_1_110 ec65329_4070_1_134

@[reducible] noncomputable def _root_.ec65329_4070_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_4070_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec65329_4070_1_6 ec65329_4070_1_31 ec65329_4070_1_164

@[reducible] noncomputable def _root_.ec65329_4070_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_4070_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_4070_1_27 ec65329_4070_1_28 ec65329_4070_1_150

@[reducible] noncomputable def _root_.ec65329_4070_1_287 :
    Nat :=
  ec65329_4070_1_21 ec65329_4070_1_266

@[reducible] noncomputable def _root_.ec65329_4070_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_282

@[reducible] noncomputable def _root_.ec65329_4070_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_279

@[reducible] noncomputable def _root_.ec65329_4070_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_280

@[reducible] noncomputable def _root_.ec65329_4070_1_292 :
    Nat :=
  Nat.add ec65329_4070_1_130 ec65329_4070_1_195

@[reducible] noncomputable def _root_.ec65329_4070_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_277

@[reducible] noncomputable def _root_.ec65329_4070_1_295 :
    Nat :=
  ec65329_4070_1_21 ec65329_4070_1_278

@[reducible] noncomputable def _root_.ec65329_4070_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_293

@[reducible] noncomputable def _root_.ec65329_4070_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_289

@[reducible] noncomputable def _root_.ec65329_4070_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_290

@[reducible] noncomputable def _root_.ec65329_4070_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_291

@[reducible] noncomputable def _root_.ec65329_4070_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1714636) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_13 ec65329_4070_1_86 ec65329_4070_1_169

@[reducible] noncomputable def _root_.ec65329_4070_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 659707206041600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_24 ec65329_4070_1_86 ec65329_4070_1_155

@[reducible] noncomputable def _root_.ec65329_4070_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2781336348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_8 ec65329_4070_1_86 ec65329_4070_1_193

@[reducible] noncomputable def _root_.ec65329_4070_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5629793052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_7 ec65329_4070_1_86 ec65329_4070_1_156

@[reducible] noncomputable def _root_.ec65329_4070_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_4070_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_4070_1_2 ec65329_4070_1_86 ec65329_4070_1_176

@[reducible] noncomputable def _root_.ec65329_4070_1_311 :
    Nat :=
  Nat.add ec65329_4070_1_200 ec65329_4070_1_211

@[reducible] noncomputable def _root_.ec65329_4070_1_312 :
    Nat :=
  Nat.add ec65329_4070_1_216 ec65329_4070_1_198

@[reducible] noncomputable def _root_.ec65329_4070_1_313 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_300

@[reducible] noncomputable def _root_.ec65329_4070_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_298

@[reducible] noncomputable def _root_.ec65329_4070_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_299

@[reducible] noncomputable def _root_.ec65329_4070_1_316 :
    Nat :=
  Nat.add ec65329_4070_1_190 ec65329_4070_1_206

@[reducible] noncomputable def _root_.ec65329_4070_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_301

@[reducible] noncomputable def _root_.ec65329_4070_1_318 :
    Nat :=
  Nat.add ec65329_4070_1_181 ec65329_4070_1_224

@[reducible] noncomputable def _root_.ec65329_4070_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_314

@[reducible] noncomputable def _root_.ec65329_4070_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_317

@[reducible] noncomputable def _root_.ec65329_4070_1_322 :
    Nat :=
  Nat.add ec65329_4070_1_250 ec65329_4070_1_179

@[reducible] noncomputable def _root_.ec65329_4070_1_323 :
    Nat :=
  Nat.add ec65329_4070_1_241 ec65329_4070_1_149

@[reducible] noncomputable def _root_.ec65329_4070_1_324 :
    Nat :=
  Nat.add ec65329_4070_1_186 ec65329_4070_1_247

@[reducible] noncomputable def _root_.ec65329_4070_1_325 :
    Nat :=
  Nat.add ec65329_4070_1_188 ec65329_4070_1_244

@[reducible] noncomputable def _root_.ec65329_4070_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_315

@[reducible] noncomputable def _root_.ec65329_4070_1_327 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_313

@[reducible] noncomputable def _root_.ec65329_4070_1_328 :
    Nat :=
  Nat.add ec65329_4070_1_175 ec65329_4070_1_255

@[reducible] noncomputable def _root_.ec65329_4070_1_329 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_312

@[reducible] noncomputable def _root_.ec65329_4070_1_330 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec65329_4070_1_316

@[reducible] noncomputable def _root_.ec65329_4070_1_331 :
    Nat :=
  ec65329_4070_1_3 ec65329_4070_1_318

@[reducible] noncomputable def _root_.ec65329_4070_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_321

@[reducible] noncomputable def _root_.ec65329_4070_1_333 :
    Nat :=
  ec65329_4070_1_240 ec65329_4070_1_257

@[reducible] noncomputable def _root_.ec65329_4070_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_327

@[reducible] noncomputable def _root_.ec65329_4070_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_326

@[reducible] noncomputable def _root_.ec65329_4070_1_336 :
    Nat :=
  Nat.add ec65329_4070_1_219 ec65329_4070_1_246

@[reducible] noncomputable def _root_.ec65329_4070_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_320

@[reducible] noncomputable def _root_.ec65329_4070_1_338 :
    Nat :=
  Nat.add ec65329_4070_1_212 ec65329_4070_1_258

@[reducible] noncomputable def _root_.ec65329_4070_1_339 :
    Nat :=
  ec65329_4070_1_16 ec65329_4070_1_322

@[reducible] noncomputable def _root_.ec65329_4070_1_340 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_323

@[reducible] noncomputable def _root_.ec65329_4070_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec65329_4070_1_324

@[reducible] noncomputable def _root_.ec65329_4070_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec65329_4070_1_328

@[reducible] noncomputable def _root_.ec65329_4070_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_334

@[reducible] noncomputable def _root_.ec65329_4070_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_4070_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_4070_1_33 ec65329_4070_1_30 ec65329_4070_1_286

@[reducible] noncomputable def _root_.ec65329_4070_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_337

@[reducible] noncomputable def _root_.ec65329_4070_1_346 :
    Nat :=
  Nat.add ec65329_4070_1_231 ec65329_4070_1_274

@[reducible] noncomputable def _root_.ec65329_4070_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) ec65329_4070_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) ec65329_4070_1_32 ec65329_4070_1_29 ec65329_4070_1_285

@[reducible] noncomputable def _root_.ec65329_4070_1_348 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_332

@[reducible] noncomputable def _root_.ec65329_4070_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_335

@[reducible] noncomputable def _root_.ec65329_4070_1_350 :
    Nat :=
  Nat.add ec65329_4070_1_272 ec65329_4070_1_236

@[reducible] noncomputable def _root_.ec65329_4070_1_351 :
    Nat :=
  ec65329_4070_1_240 ec65329_4070_1_264

@[reducible] noncomputable def _root_.ec65329_4070_1_352 :
    Nat :=
  ec65329_4070_1_3 ec65329_4070_1_338

@[reducible] noncomputable def _root_.ec65329_4070_1_354 :
    Nat :=
  Nat.add ec65329_4070_1_239 ec65329_4070_1_276

@[reducible] noncomputable def _root_.ec65329_4070_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_349

@[reducible] noncomputable def _root_.ec65329_4070_1_356 :
    Nat :=
  Nat.add ec65329_4070_1_237 ec65329_4070_1_281

@[reducible] noncomputable def _root_.ec65329_4070_1_357 :
    Nat :=
  Nat.add ec65329_4070_1_246 ec65329_4070_1_271

@[reducible] noncomputable def _root_.ec65329_4070_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_345

@[reducible] noncomputable def _root_.ec65329_4070_1_359 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_343

@[reducible] noncomputable def _root_.ec65329_4070_1_360 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_348

@[reducible] noncomputable def _root_.ec65329_4070_1_361 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1663)) ec65329_4070_1_350

@[reducible] noncomputable def _root_.ec65329_4070_1_362 :
    Nat :=
  ec65329_4070_1_16 ec65329_4070_1_346

@[reducible] noncomputable def _root_.ec65329_4070_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_355

@[reducible] noncomputable def _root_.ec65329_4070_1_364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_4070_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec65329_4070_1_4 ec65329_4070_1_283 ec65329_4070_1_161

@[reducible] noncomputable def _root_.ec65329_4070_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_360

@[reducible] noncomputable def _root_.ec65329_4070_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_359

@[reducible] noncomputable def _root_.ec65329_4070_1_367 :
    Nat :=
  Nat.add ec65329_4070_1_262 ec65329_4070_1_260

@[reducible] noncomputable def _root_.ec65329_4070_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1714636) ec65329_4070_1_358

@[reducible] noncomputable def _root_.ec65329_4070_1_369 :
    Nat :=
  Nat.add ec65329_4070_1_292 ec65329_4070_1_214

@[reducible] noncomputable def _root_.ec65329_4070_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec65329_4070_1_356

@[reducible] noncomputable def _root_.ec65329_4070_1_371 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_368

@[reducible] noncomputable def _root_.ec65329_4070_1_372 :
    Nat :=
  ec65329_4070_1_3 ec65329_4070_1_354

@[reducible] noncomputable def _root_.ec65329_4070_1_373 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_368

@[reducible] noncomputable def _root_.ec65329_4070_1_374 :
    Nat :=
  ec65329_4070_1_373 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_375 :
    Nat :=
  ec65329_4070_1_371 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_363

@[reducible] noncomputable def _root_.ec65329_4070_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec65329_4070_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec65329_4070_1_26 ec65329_4070_1_288 ec65329_4070_1_166

@[reducible] noncomputable def _root_.ec65329_4070_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_366

@[reducible] noncomputable def _root_.ec65329_4070_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_4070_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec65329_4070_1_19 ec65329_4070_1_288 ec65329_4070_1_197

@[reducible] noncomputable def _root_.ec65329_4070_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_4070_1_18) :=
  ec65329_4070_1_49 ec65329_4070_1_294 ec65329_4070_1_160

@[reducible] noncomputable def _root_.ec65329_4070_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_4070_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec65329_4070_1_11 ec65329_4070_1_288 ec65329_4070_1_152

@[reducible] noncomputable def _root_.ec65329_4070_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_365

@[reducible] noncomputable def _root_.ec65329_4070_1_383 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_13

@[reducible] noncomputable def _root_.ec65329_4070_1_384 :
    Nat :=
  Nat.mul (nat_lit 8) ec65329_4070_1_374

@[reducible] noncomputable def _root_.ec65329_4070_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_378

@[reducible] noncomputable def _root_.ec65329_4070_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_382

@[reducible] noncomputable def _root_.ec65329_4070_1_387 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_13

@[reducible] noncomputable def _root_.ec65329_4070_1_388 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_375

@[reducible] noncomputable def _root_.ec65329_4070_1_389 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_374

@[reducible] noncomputable def _root_.ec65329_4070_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 659707206041600) ec65329_4070_1_376

@[reducible] noncomputable def _root_.ec65329_4070_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347

@[reducible] noncomputable def _root_.ec65329_4070_1_392 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_390

@[reducible] noncomputable def _root_.ec65329_4070_1_396 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_390

@[reducible] noncomputable def _root_.ec65329_4070_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_385

@[reducible] noncomputable def _root_.ec65329_4070_1_401 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_47

@[reducible] noncomputable def _root_.ec65329_4070_1_403 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_47

@[reducible] noncomputable def _root_.ec65329_4070_1_404 :
    Nat :=
  ec65329_4070_1_392 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_386

@[reducible] noncomputable def _root_.ec65329_4070_1_406 :
    Nat :=
  ec65329_4070_1_396 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_407 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_383

@[reducible] noncomputable def _root_.ec65329_4070_1_410 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 70758)) ec65329_4070_1_389

@[reducible] noncomputable def _root_.ec65329_4070_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364

@[reducible] noncomputable def _root_.ec65329_4070_1_413 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_67

@[reducible] noncomputable def _root_.ec65329_4070_1_414 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec65329_4070_1_406

@[reducible] noncomputable def _root_.ec65329_4070_1_415 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_24

@[reducible] noncomputable def _root_.ec65329_4070_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2781336348) ec65329_4070_1_398

@[reducible] noncomputable def _root_.ec65329_4070_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5629793052) ec65329_4070_1_405

@[reducible] noncomputable def _root_.ec65329_4070_1_418 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec65329_4070_1_404

@[reducible] noncomputable def _root_.ec65329_4070_1_419 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_24

@[reducible] noncomputable def _root_.ec65329_4070_1_420 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_67

@[reducible] noncomputable def _root_.ec65329_4070_1_421 :
    Nat :=
  Nat.mul (nat_lit 70) ec65329_4070_1_406

@[reducible] noncomputable def _root_.ec65329_4070_1_422 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_406

@[reducible] noncomputable def _root_.ec65329_4070_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377

@[reducible] noncomputable def _root_.ec65329_4070_1_427 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_407

@[reducible] noncomputable def _root_.ec65329_4070_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) ec65329_4070_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) ec65329_4070_1_69 ec65329_4070_1_31 ec65329_4070_1_344

@[reducible] noncomputable def _root_.ec65329_4070_1_429 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_417

@[reducible] noncomputable def _root_.ec65329_4070_1_430 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_416

@[reducible] noncomputable def _root_.ec65329_4070_1_431 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_417

@[reducible] noncomputable def _root_.ec65329_4070_1_432 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_416

@[reducible] noncomputable def _root_.ec65329_4070_1_433 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_413

@[reducible] noncomputable def _root_.ec65329_4070_1_434 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_122

@[reducible] noncomputable def _root_.ec65329_4070_1_435 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_37

@[reducible] noncomputable def _root_.ec65329_4070_1_436 :
    Nat :=
  ec65329_4070_1_429 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_437 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_37

@[reducible] noncomputable def _root_.ec65329_4070_1_440 :
    Nat :=
  ec65329_4070_1_430 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_441 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_415

@[reducible] noncomputable def _root_.ec65329_4070_1_442 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_122

@[reducible] noncomputable def _root_.ec65329_4070_1_443 :
    Nat :=
  ec65329_4070_1_432 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_444 :
    Nat :=
  ec65329_4070_1_431 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 164926716805119)) ec65329_4070_1_422

@[reducible] noncomputable def _root_.ec65329_4070_1_446 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_434

@[reducible] noncomputable def _root_.ec65329_4070_1_447 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_159

@[reducible] noncomputable def _root_.ec65329_4070_1_448 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec65329_4070_1_443

@[reducible] noncomputable def _root_.ec65329_4070_1_449 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_4070_1_442

@[reducible] noncomputable def _root_.ec65329_4070_1_450 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_77

@[reducible] noncomputable def _root_.ec65329_4070_1_451 :
    Nat :=
  Nat.mul (nat_lit 1) ec65329_4070_1_434

@[reducible] noncomputable def _root_.ec65329_4070_1_452 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec65329_4070_1_444

@[reducible] noncomputable def _root_.ec65329_4070_1_453 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_77

@[reducible] noncomputable def _root_.ec65329_4070_1_454 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_436

@[reducible] noncomputable def _root_.ec65329_4070_1_455 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_7

@[reducible] noncomputable def _root_.ec65329_4070_1_456 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_443

@[reducible] noncomputable def _root_.ec65329_4070_1_457 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_8

@[reducible] noncomputable def _root_.ec65329_4070_1_458 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_7

@[reducible] noncomputable def _root_.ec65329_4070_1_459 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_8

@[reducible] noncomputable def _root_.ec65329_4070_1_460 :
    Nat :=
  Nat.mul (nat_lit 69) ec65329_4070_1_440

@[reducible] noncomputable def _root_.ec65329_4070_1_461 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_159

@[reducible] noncomputable def _root_.ec65329_4070_1_462 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_444

@[reducible] noncomputable def _root_.ec65329_4070_1_463 :
    Nat :=
  Nat.add ec65329_4070_1_357 ec65329_4070_1_223

@[reducible] noncomputable def _root_.ec65329_4070_1_464 :
    Nat :=
  Nat.add ec65329_4070_1_336 ec65329_4070_1_265

@[reducible] noncomputable def _root_.ec65329_4070_1_465 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_441

@[reducible] noncomputable def _root_.ec65329_4070_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec65329_4070_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec65329_4070_1_44 ec65329_4070_1_30 ec65329_4070_1_379

@[reducible] noncomputable def _root_.ec65329_4070_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec65329_4070_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec65329_4070_1_52 ec65329_4070_1_29 ec65329_4070_1_381

@[reducible] noncomputable def _root_.ec65329_4070_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) ec65329_4070_1_35) :=
  ec65329_4070_1_84 ec65329_4070_1_28 ec65329_4070_1_380

@[reducible] noncomputable def _root_.ec65329_4070_1_469 :
    Nat → Nat :=
  Nat.add ec65329_4070_1_458

@[reducible] noncomputable def _root_.ec65329_4070_1_470 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_38

@[reducible] noncomputable def _root_.ec65329_4070_1_471 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_457

@[reducible] noncomputable def _root_.ec65329_4070_1_472 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_38

@[reducible] noncomputable def _root_.ec65329_4070_1_473 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_225

@[reducible] noncomputable def _root_.ec65329_4070_1_474 :
    Nat :=
  Nat.add ec65329_4070_1_367 ec65329_4070_1_233

@[reducible] noncomputable def _root_.ec65329_4070_1_475 :
    Nat :=
  Nat.add ec65329_4070_1_238 ec65329_4070_1_369

@[reducible] noncomputable def _root_.ec65329_4070_1_476 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_455

@[reducible] noncomputable def _root_.ec65329_4070_1_477 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_42

@[reducible] noncomputable def _root_.ec65329_4070_1_478 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_132

@[reducible] noncomputable def _root_.ec65329_4070_1_479 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_225

@[reducible] noncomputable def _root_.ec65329_4070_1_480 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_132

@[reducible] noncomputable def _root_.ec65329_4070_1_481 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_42

@[reducible] noncomputable def _root_.ec65329_4070_1_482 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_453

@[reducible] noncomputable def _root_.ec65329_4070_1_483 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39058282)) ec65329_4070_1_462

@[reducible] noncomputable def _root_.ec65329_4070_1_484 :
    Nat :=
  ec65329_4070_1_21 ec65329_4070_1_464

@[reducible] noncomputable def _root_.ec65329_4070_1_485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19528554)) ec65329_4070_1_456

@[reducible] noncomputable def _root_.ec65329_4070_1_486 :
    Nat :=
  ec65329_4070_1_21 ec65329_4070_1_463

@[reducible] noncomputable def _root_.ec65329_4070_1_487 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_180

@[reducible] noncomputable def _root_.ec65329_4070_1_488 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_79

@[reducible] noncomputable def _root_.ec65329_4070_1_489 :
    Nat :=
  Nat.mul (nat_lit 1) ec65329_4070_1_480

@[reducible] noncomputable def _root_.ec65329_4070_1_490 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_73

@[reducible] noncomputable def _root_.ec65329_4070_1_491 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_252

@[reducible] noncomputable def _root_.ec65329_4070_1_492 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_180

@[reducible] noncomputable def _root_.ec65329_4070_1_493 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_79

@[reducible] noncomputable def _root_.ec65329_4070_1_494 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_478

@[reducible] noncomputable def _root_.ec65329_4070_1_495 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_252

@[reducible] noncomputable def _root_.ec65329_4070_1_496 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_73

@[reducible] noncomputable def _root_.ec65329_4070_1_497 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431)) ec65329_4070_1_476

@[reducible] noncomputable def _root_.ec65329_4070_1_498 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_471

@[reducible] noncomputable def _root_.ec65329_4070_1_499 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec65329_4070_1_474

@[reducible] noncomputable def _root_.ec65329_4070_1_500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec65329_4070_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_4070_1_40 ec65329_4070_1_288 ec65329_4070_1_310

@[reducible] noncomputable def _root_.ec65329_4070_1_501 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_488

@[reducible] noncomputable def _root_.ec65329_4070_1_502 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_213

@[reducible] noncomputable def _root_.ec65329_4070_1_503 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_496

@[reducible] noncomputable def _root_.ec65329_4070_1_504 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_118

@[reducible] noncomputable def _root_.ec65329_4070_1_505 :
    Nat :=
  Nat.add ec65329_4070_1_370 ec65329_4070_1_259

@[reducible] noncomputable def _root_.ec65329_4070_1_506 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_118

@[reducible] noncomputable def _root_.ec65329_4070_1_507 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_269

@[reducible] noncomputable def _root_.ec65329_4070_1_508 :
    Nat :=
  Nat.add ec65329_4070_1_275 ec65329_4070_1_361

@[reducible] noncomputable def _root_.ec65329_4070_1_509 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_269

@[reducible] noncomputable def _root_.ec65329_4070_1_510 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_491

@[reducible] noncomputable def _root_.ec65329_4070_1_511 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_213

@[reducible] noncomputable def _root_.ec65329_4070_1_512 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_124

@[reducible] noncomputable def _root_.ec65329_4070_1_513 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_124

@[reducible] noncomputable def _root_.ec65329_4070_1_514 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_245

@[reducible] noncomputable def _root_.ec65329_4070_1_515 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_245

@[reducible] noncomputable def _root_.ec65329_4070_1_516 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_512

@[reducible] noncomputable def _root_.ec65329_4070_1_517 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_277

@[reducible] noncomputable def _root_.ec65329_4070_1_519 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_178

@[reducible] noncomputable def _root_.ec65329_4070_1_520 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_187

@[reducible] noncomputable def _root_.ec65329_4070_1_521 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_4070_1_513

@[reducible] noncomputable def _root_.ec65329_4070_1_523 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_178

@[reducible] noncomputable def _root_.ec65329_4070_1_525 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_4070_1_504

@[reducible] noncomputable def _root_.ec65329_4070_1_527 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4070_1_506

@[reducible] noncomputable def _root_.ec65329_4070_1_528 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_187

@[reducible] noncomputable def _root_.ec65329_4070_1_529 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_277

@[reducible] noncomputable def _root_.ec65329_4070_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428

@[reducible] noncomputable def _root_.ec65329_4070_1_534 :
    Nat :=
  Nat.add ec65329_4070_1_325 ec65329_4070_1_329

@[reducible] noncomputable def _root_.ec65329_4070_1_538 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466

@[reducible] noncomputable def _root_.ec65329_4070_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467

@[reducible] noncomputable def _root_.ec65329_4070_1_542 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_207

@[reducible] noncomputable def _root_.ec65329_4070_1_545 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec65329_4070_1_120 ec65329_4070_1_468

@[reducible] noncomputable def _root_.ec65329_4070_1_546 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_270

@[reducible] noncomputable def _root_.ec65329_4070_1_549 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_529

@[reducible] noncomputable def _root_.ec65329_4070_1_553 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_270

@[reducible] noncomputable def _root_.ec65329_4070_1_554 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_227

@[reducible] noncomputable def _root_.ec65329_4070_1_555 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_207

@[reducible] noncomputable def _root_.ec65329_4070_1_556 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_293

@[reducible] noncomputable def _root_.ec65329_4070_1_557 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_227

@[reducible] noncomputable def _root_.ec65329_4070_1_558 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_293

@[reducible] noncomputable def _root_.ec65329_4070_1_561 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_517

@[reducible] noncomputable def _root_.ec65329_4070_1_569 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_282

@[reducible] noncomputable def _root_.ec65329_4070_1_570 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_298

@[reducible] noncomputable def _root_.ec65329_4070_1_571 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_253

@[reducible] noncomputable def _root_.ec65329_4070_1_572 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_256

@[reducible] noncomputable def _root_.ec65329_4070_1_573 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_282

@[reducible] noncomputable def _root_.ec65329_4070_1_574 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_556

@[reducible] noncomputable def _root_.ec65329_4070_1_575 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_298

@[reducible] noncomputable def _root_.ec65329_4070_1_576 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_253

@[reducible] noncomputable def _root_.ec65329_4070_1_577 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_256

@[reducible] noncomputable def _root_.ec65329_4070_1_578 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_263

@[reducible] noncomputable def _root_.ec65329_4070_1_579 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_314

@[reducible] noncomputable def _root_.ec65329_4070_1_580 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_273

@[reducible] noncomputable def _root_.ec65329_4070_1_581 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_263

@[reducible] noncomputable def _root_.ec65329_4070_1_582 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_273

@[reducible] noncomputable def _root_.ec65329_4070_1_583 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_314

@[reducible] noncomputable def _root_.ec65329_4070_1_584 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_571

@[reducible] noncomputable def _root_.ec65329_4070_1_585 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_289

@[reducible] noncomputable def _root_.ec65329_4070_1_586 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_289

@[reducible] noncomputable def _root_.ec65329_4070_1_587 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_572

@[reducible] noncomputable def _root_.ec65329_4070_1_588 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4799)) ec65329_4070_1_574

@[reducible] noncomputable def _root_.ec65329_4070_1_589 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_320

@[reducible] noncomputable def _root_.ec65329_4070_1_590 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_280

@[reducible] noncomputable def _root_.ec65329_4070_1_591 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_320

@[reducible] noncomputable def _root_.ec65329_4070_1_592 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_299

@[reducible] noncomputable def _root_.ec65329_4070_1_593 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_299

@[reducible] noncomputable def _root_.ec65329_4070_1_594 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_280

@[reducible] noncomputable def _root_.ec65329_4070_1_595 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_279

@[reducible] noncomputable def _root_.ec65329_4070_1_596 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_279

@[reducible] noncomputable def _root_.ec65329_4070_1_597 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_596

@[reducible] noncomputable def _root_.ec65329_4070_1_598 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4070_1_594

@[reducible] noncomputable def _root_.ec65329_4070_1_599 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_291

@[reducible] noncomputable def _root_.ec65329_4070_1_600 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_590

@[reducible] noncomputable def _root_.ec65329_4070_1_601 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_290

@[reducible] noncomputable def _root_.ec65329_4070_1_602 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_315

@[reducible] noncomputable def _root_.ec65329_4070_1_603 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_315

@[reducible] noncomputable def _root_.ec65329_4070_1_604 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_291

@[reducible] noncomputable def _root_.ec65329_4070_1_605 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_337

@[reducible] noncomputable def _root_.ec65329_4070_1_606 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_290

@[reducible] noncomputable def _root_.ec65329_4070_1_607 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4070_1_595

@[reducible] noncomputable def _root_.ec65329_4070_1_608 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4070_1_591

@[reducible] noncomputable def _root_.ec65329_4070_1_609 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_337

@[reducible] noncomputable def _root_.ec65329_4070_1_610 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_301

@[reducible] noncomputable def _root_.ec65329_4070_1_611 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_603

@[reducible] noncomputable def _root_.ec65329_4070_1_612 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_300

@[reducible] noncomputable def _root_.ec65329_4070_1_613 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_345

@[reducible] noncomputable def _root_.ec65329_4070_1_614 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_345

@[reducible] noncomputable def _root_.ec65329_4070_1_615 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_300

@[reducible] noncomputable def _root_.ec65329_4070_1_616 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_326

@[reducible] noncomputable def _root_.ec65329_4070_1_617 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_326

@[reducible] noncomputable def _root_.ec65329_4070_1_618 :
    Nat :=
  ec65329_4070_1_371 ec65329_4070_1_358

@[reducible] noncomputable def _root_.ec65329_4070_1_619 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_317

@[reducible] noncomputable def _root_.ec65329_4070_1_620 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_313

@[reducible] noncomputable def _root_.ec65329_4070_1_621 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_313

@[reducible] noncomputable def _root_.ec65329_4070_1_622 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_317

@[reducible] noncomputable def _root_.ec65329_4070_1_623 :
    Nat :=
  ec65329_4070_1_373 ec65329_4070_1_358

@[reducible] noncomputable def _root_.ec65329_4070_1_624 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_335

@[reducible] noncomputable def _root_.ec65329_4070_1_625 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_335

@[reducible] noncomputable def _root_.ec65329_4070_1_626 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638374)) ec65329_4070_1_611

@[reducible] noncomputable def _root_.ec65329_4070_1_627 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_321

@[reducible] noncomputable def _root_.ec65329_4070_1_628 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_349

@[reducible] noncomputable def _root_.ec65329_4070_1_629 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_349

@[reducible] noncomputable def _root_.ec65329_4070_1_630 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_321

@[reducible] noncomputable def _root_.ec65329_4070_1_631 :
    Nat :=
  Nat.add ec65329_4070_1_287 ec65329_4070_1_484

@[reducible] noncomputable def _root_.ec65329_4070_1_632 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_327

@[reducible] noncomputable def _root_.ec65329_4070_1_633 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_327

@[reducible] noncomputable def _root_.ec65329_4070_1_634 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_334

@[reducible] noncomputable def _root_.ec65329_4070_1_635 :
    Nat :=
  Nat.add ec65329_4070_1_295 ec65329_4070_1_486

@[reducible] noncomputable def _root_.ec65329_4070_1_636 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_332

@[reducible] noncomputable def _root_.ec65329_4070_1_637 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_355

@[reducible] noncomputable def _root_.ec65329_4070_1_638 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_334

@[reducible] noncomputable def _root_.ec65329_4070_1_639 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_355

@[reducible] noncomputable def _root_.ec65329_4070_1_640 :
    Nat :=
  Nat.mul (nat_lit 65536) ec65329_4070_1_629

@[reducible] noncomputable def _root_.ec65329_4070_1_641 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_332

@[reducible] noncomputable def _root_.ec65329_4070_1_643 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_348

@[reducible] noncomputable def _root_.ec65329_4070_1_644 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_343

@[reducible] noncomputable def _root_.ec65329_4070_1_645 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_348

@[reducible] noncomputable def _root_.ec65329_4070_1_646 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_363

@[reducible] noncomputable def _root_.ec65329_4070_1_647 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_343

@[reducible] noncomputable def _root_.ec65329_4070_1_648 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_363

@[reducible] noncomputable def _root_.ec65329_4070_1_649 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_359

@[reducible] noncomputable def _root_.ec65329_4070_1_650 :
    Nat :=
  ec65329_4070_1_392 ec65329_4070_1_376

@[reducible] noncomputable def _root_.ec65329_4070_1_651 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_360

@[reducible] noncomputable def _root_.ec65329_4070_1_652 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_360

@[reducible] noncomputable def _root_.ec65329_4070_1_653 :
    Nat :=
  ec65329_4070_1_396 ec65329_4070_1_376

@[reducible] noncomputable def _root_.ec65329_4070_1_654 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_359

@[reducible] noncomputable def _root_.ec65329_4070_1_655 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_365

@[reducible] noncomputable def _root_.ec65329_4070_1_656 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_366

@[reducible] noncomputable def _root_.ec65329_4070_1_657 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_366

@[reducible] noncomputable def _root_.ec65329_4070_1_658 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_365

@[reducible] noncomputable def _root_.ec65329_4070_1_659 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_378

@[reducible] noncomputable def _root_.ec65329_4070_1_660 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4070_1_656

@[reducible] noncomputable def _root_.ec65329_4070_1_661 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_382

@[reducible] noncomputable def _root_.ec65329_4070_1_662 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_378

@[reducible] noncomputable def _root_.ec65329_4070_1_663 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_382

@[reducible] noncomputable def _root_.ec65329_4070_1_664 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_385

@[reducible] noncomputable def _root_.ec65329_4070_1_665 :
    Nat :=
  Nat.mul (nat_lit 65536) ec65329_4070_1_661

@[reducible] noncomputable def _root_.ec65329_4070_1_666 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_385

@[reducible] noncomputable def _root_.ec65329_4070_1_667 :
    Nat :=
  Nat.mul (nat_lit 65536) ec65329_4070_1_662

@[reducible] noncomputable def _root_.ec65329_4070_1_668 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_386

@[reducible] noncomputable def _root_.ec65329_4070_1_669 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_386

@[reducible] noncomputable def _root_.ec65329_4070_1_670 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_660

@[reducible] noncomputable def _root_.ec65329_4070_1_671 :
    Nat :=
  ec65329_4070_1_431 ec65329_4070_1_405

@[reducible] noncomputable def _root_.ec65329_4070_1_672 :
    Nat :=
  ec65329_4070_1_430 ec65329_4070_1_398

@[reducible] noncomputable def _root_.ec65329_4070_1_673 :
    Nat :=
  ec65329_4070_1_432 ec65329_4070_1_398

@[reducible] noncomputable def _root_.ec65329_4070_1_674 :
    Nat :=
  ec65329_4070_1_429 ec65329_4070_1_405

@[reducible] noncomputable def _root_.ec65329_4070_1_675 :
    Nat :=
  Nat.add ec65329_4070_1_388 ec65329_4070_1_446

@[reducible] noncomputable def _root_.ec65329_4070_1_676 :
    Nat :=
  Nat.add ec65329_4070_1_433 ec65329_4070_1_403

@[reducible] noncomputable def _root_.ec65329_4070_1_677 :
    Nat :=
  Nat.add ec65329_4070_1_372 ec65329_4070_1_499

@[reducible] noncomputable def _root_.ec65329_4070_1_678 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_676

@[reducible] noncomputable def _root_.ec65329_4070_1_679 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1210)) ec65329_4070_1_675

@[reducible] noncomputable def _root_.ec65329_4070_1_680 :
    Nat :=
  Nat.add ec65329_4070_1_461 ec65329_4070_1_420

@[reducible] noncomputable def _root_.ec65329_4070_1_681 :
    Nat :=
  ec65329_4070_1_9 ec65329_4070_1_680

@[reducible] noncomputable def _root_.ec65329_4070_1_682 :
    Nat :=
  Nat.add ec65329_4070_1_494 ec65329_4070_1_421

@[reducible] noncomputable def _root_.ec65329_4070_1_683 :
    Nat :=
  Nat.add ec65329_4070_1_482 ec65329_4070_1_435

@[reducible] noncomputable def _root_.ec65329_4070_1_684 :
    Nat :=
  Nat.add ec65329_4070_1_442 ec65329_4070_1_495

@[reducible] noncomputable def _root_.ec65329_4070_1_685 :
    Nat :=
  Nat.add ec65329_4070_1_473 ec65329_4070_1_447

@[reducible] noncomputable def _root_.ec65329_4070_1_686 :
    Nat :=
  Nat.add ec65329_4070_1_556 ec65329_4070_1_384

@[reducible] noncomputable def _root_.ec65329_4070_1_687 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_683

@[reducible] noncomputable def _root_.ec65329_4070_1_688 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec65329_4070_1_682

@[reducible] noncomputable def _root_.ec65329_4070_1_689 :
    Nat :=
  Nat.add ec65329_4070_1_401 ec65329_4070_1_558

@[reducible] noncomputable def _root_.ec65329_4070_1_690 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec65329_4070_1_684

@[reducible] noncomputable def _root_.ec65329_4070_1_691 :
    Nat :=
  ec65329_4070_1_9 ec65329_4070_1_685

@[reducible] noncomputable def _root_.ec65329_4070_1_692 :
    Nat :=
  Nat.add ec65329_4070_1_418 ec65329_4070_1_546

@[reducible] noncomputable def _root_.ec65329_4070_1_693 :
    Nat :=
  Nat.add ec65329_4070_1_454 ec65329_4070_1_516

@[reducible] noncomputable def _root_.ec65329_4070_1_694 :
    Nat :=
  Nat.add ec65329_4070_1_501 ec65329_4070_1_472

@[reducible] noncomputable def _root_.ec65329_4070_1_695 :
    Nat :=
  Nat.add ec65329_4070_1_460 ec65329_4070_1_527

@[reducible] noncomputable def _root_.ec65329_4070_1_696 :
    Nat :=
  Nat.add ec65329_4070_1_503 ec65329_4070_1_481

@[reducible] noncomputable def _root_.ec65329_4070_1_697 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2457599)) ec65329_4070_1_692

@[reducible] noncomputable def _root_.ec65329_4070_1_698 :
    Nat :=
  Nat.add ec65329_4070_1_487 ec65329_4070_1_502

@[reducible] noncomputable def _root_.ec65329_4070_1_699 :
    Nat :=
  Nat.add ec65329_4070_1_449 ec65329_4070_1_561

@[reducible] noncomputable def _root_.ec65329_4070_1_700 :
    Nat :=
  Nat.add ec65329_4070_1_583 ec65329_4070_1_420

@[reducible] noncomputable def _root_.ec65329_4070_1_701 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2228206)) ec65329_4070_1_695

@[reducible] noncomputable def _root_.ec65329_4070_1_702 :
    Nat :=
  ec65329_4070_1_23 ec65329_4070_1_694

@[reducible] noncomputable def _root_.ec65329_4070_1_703 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_696

@[reducible] noncomputable def _root_.ec65329_4070_1_704 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4456430)) ec65329_4070_1_693

@[reducible] noncomputable def _root_.ec65329_4070_1_705 :
    Nat :=
  Nat.add ec65329_4070_1_575 ec65329_4070_1_451

@[reducible] noncomputable def _root_.ec65329_4070_1_706 :
    Nat :=
  Nat.add ec65329_4070_1_510 ec65329_4070_1_507

@[reducible] noncomputable def _root_.ec65329_4070_1_707 :
    Nat :=
  Nat.add ec65329_4070_1_528 ec65329_4070_1_493

@[reducible] noncomputable def _root_.ec65329_4070_1_708 :
    Nat :=
  Nat.add ec65329_4070_1_523 ec65329_4070_1_490

@[reducible] noncomputable def _root_.ec65329_4070_1_709 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec65329_4070_1_699

@[reducible] noncomputable def _root_.ec65329_4070_1_710 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_698

@[reducible] noncomputable def _root_.ec65329_4070_1_711 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_700

@[reducible] noncomputable def _root_.ec65329_4070_1_712 :
    Nat :=
  Nat.add ec65329_4070_1_387 ec65329_4070_1_623

@[reducible] noncomputable def _root_.ec65329_4070_1_713 :
    Nat :=
  Nat.add ec65329_4070_1_603 ec65329_4070_1_414

@[reducible] noncomputable def _root_.ec65329_4070_1_715 :
    Nat :=
  ec65329_4070_1_14 ec65329_4070_1_707

@[reducible] noncomputable def _root_.ec65329_4070_1_716 :
    Nat :=
  ec65329_4070_1_15 ec65329_4070_1_708

@[reducible] noncomputable def _root_.ec65329_4070_1_717 :
    Nat :=
  Nat.add ec65329_4070_1_593 ec65329_4070_1_450

@[reducible] noncomputable def _root_.ec65329_4070_1_718 :
    Nat :=
  Nat.add ec65329_4070_1_549 ec65329_4070_1_509

@[reducible] noncomputable def _root_.ec65329_4070_1_719 :
    Nat :=
  Nat.add ec65329_4070_1_437 ec65329_4070_1_602

@[reducible] noncomputable def _root_.ec65329_4070_1_720 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_712

@[reducible] noncomputable def _root_.ec65329_4070_1_721 :
    Nat :=
  Nat.add ec65329_4070_1_504 ec65329_4070_1_576

@[reducible] noncomputable def _root_.ec65329_4070_1_722 :
    Nat :=
  Nat.add ec65329_4070_1_553 ec65329_4070_1_514

@[reducible] noncomputable def _root_.ec65329_4070_1_723 :
    Nat :=
  Nat.add ec65329_4070_1_585 ec65329_4070_1_492

@[reducible] noncomputable def _root_.ec65329_4070_1_724 :
    Nat :=
  Nat.add ec65329_4070_1_554 ec65329_4070_1_520

@[reducible] noncomputable def _root_.ec65329_4070_1_725 :
    Nat :=
  Nat.add ec65329_4070_1_513 ec65329_4070_1_577

@[reducible] noncomputable def _root_.ec65329_4070_1_726 :
    Nat :=
  Nat.add ec65329_4070_1_555 ec65329_4070_1_519

@[reducible] noncomputable def _root_.ec65329_4070_1_727 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_717

@[reducible] noncomputable def _root_.ec65329_4070_1_728 :
    Nat :=
  ec65329_4070_1_9 ec65329_4070_1_718

@[reducible] noncomputable def _root_.ec65329_4070_1_729 :
    Nat :=
  Nat.add ec65329_4070_1_515 ec65329_4070_1_569

@[reducible] noncomputable def _root_.ec65329_4070_1_730 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 134217215)) ec65329_4070_1_725

@[reducible] noncomputable def _root_.ec65329_4070_1_731 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_722

@[reducible] noncomputable def _root_.ec65329_4070_1_732 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_723

@[reducible] noncomputable def _root_.ec65329_4070_1_733 :
    Nat :=
  ec65329_4070_1_14 ec65329_4070_1_724

@[reducible] noncomputable def _root_.ec65329_4070_1_734 :
    Nat :=
  ec65329_4070_1_15 ec65329_4070_1_726

@[reducible] noncomputable def _root_.ec65329_4070_1_735 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 67108351)) ec65329_4070_1_721

@[reducible] noncomputable def _root_.ec65329_4070_1_737 :
    Nat :=
  Nat.add ec65329_4070_1_625 ec65329_4070_1_450

@[reducible] noncomputable def _root_.ec65329_4070_1_738 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_729

@[reducible] noncomputable def _root_.ec65329_4070_1_739 :
    Nat :=
  Nat.add ec65329_4070_1_616 ec65329_4070_1_489

@[reducible] noncomputable def _root_.ec65329_4070_1_740 :
    Nat :=
  Nat.add ec65329_4070_1_627 ec65329_4070_1_452

@[reducible] noncomputable def _root_.ec65329_4070_1_741 :
    Nat :=
  Nat.add ec65329_4070_1_633 ec65329_4070_1_448

@[reducible] noncomputable def _root_.ec65329_4070_1_742 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_737

@[reducible] noncomputable def _root_.ec65329_4070_1_743 :
    Nat :=
  Nat.add ec65329_4070_1_419 ec65329_4070_1_653

@[reducible] noncomputable def _root_.ec65329_4070_1_744 :
    Nat :=
  Nat.add ec65329_4070_1_521 ec65329_4070_1_598

@[reducible] noncomputable def _root_.ec65329_4070_1_745 :
    Nat :=
  Nat.add ec65329_4070_1_525 ec65329_4070_1_597

@[reducible] noncomputable def _root_.ec65329_4070_1_747 :
    Nat :=
  Nat.add ec65329_4070_1_584 ec65329_4070_1_581

@[reducible] noncomputable def _root_.ec65329_4070_1_748 :
    Nat :=
  Nat.add ec65329_4070_1_587 ec65329_4070_1_580

@[reducible] noncomputable def _root_.ec65329_4070_1_749 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262141)) ec65329_4070_1_745

@[reducible] noncomputable def _root_.ec65329_4070_1_750 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 524285)) ec65329_4070_1_744

@[reducible] noncomputable def _root_.ec65329_4070_1_751 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_743

@[reducible] noncomputable def _root_.ec65329_4070_1_752 :
    Nat :=
  Nat.add ec65329_4070_1_586 ec65329_4070_1_592

@[reducible] noncomputable def _root_.ec65329_4070_1_753 :
    Nat :=
  Nat.add ec65329_4070_1_579 ec65329_4070_1_589

@[reducible] noncomputable def _root_.ec65329_4070_1_754 :
    Nat :=
  ec65329_4070_1_469 ec65329_4070_1_655

@[reducible] noncomputable def _root_.ec65329_4070_1_755 :
    Nat :=
  Nat.add ec65329_4070_1_607 ec65329_4070_1_578

@[reducible] noncomputable def _root_.ec65329_4070_1_756 :
    Nat :=
  Nat.add ec65329_4070_1_600 ec65329_4070_1_582

@[reducible] noncomputable def _root_.ec65329_4070_1_757 :
    Nat :=
  Nat.add ec65329_4070_1_477 ec65329_4070_1_657

@[reducible] noncomputable def _root_.ec65329_4070_1_758 :
    Nat :=
  Nat.add ec65329_4070_1_654 ec65329_4070_1_490

@[reducible] noncomputable def _root_.ec65329_4070_1_759 :
    Nat :=
  Nat.add ec65329_4070_1_470 ec65329_4070_1_658

@[reducible] noncomputable def _root_.ec65329_4070_1_760 :
    Nat :=
  Nat.add ec65329_4070_1_651 ec65329_4070_1_493

@[reducible] noncomputable def _root_.ec65329_4070_1_761 :
    Nat :=
  ec65329_4070_1_15 ec65329_4070_1_755

@[reducible] noncomputable def _root_.ec65329_4070_1_762 :
    Nat :=
  ec65329_4070_1_14 ec65329_4070_1_756

@[reducible] noncomputable def _root_.ec65329_4070_1_763 :
    Nat :=
  ec65329_4070_1_23 ec65329_4070_1_754

@[reducible] noncomputable def _root_.ec65329_4070_1_764 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_758

@[reducible] noncomputable def _root_.ec65329_4070_1_765 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_760

@[reducible] noncomputable def _root_.ec65329_4070_1_766 :
    Nat :=
  Nat.add ec65329_4070_1_459 ec65329_4070_1_673

@[reducible] noncomputable def _root_.ec65329_4070_1_767 :
    Nat :=
  Nat.add ec65329_4070_1_606 ec65329_4070_1_612

@[reducible] noncomputable def _root_.ec65329_4070_1_768 :
    Nat :=
  ec65329_4070_1_469 ec65329_4070_1_671

@[reducible] noncomputable def _root_.ec65329_4070_1_769 :
    Nat :=
  Nat.add ec65329_4070_1_599 ec65329_4070_1_610

@[reducible] noncomputable def _root_.ec65329_4070_1_770 :
    Nat :=
  Nat.add ec65329_4070_1_427 ec65329_4070_1_679

@[reducible] noncomputable def _root_.ec65329_4070_1_771 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_766

@[reducible] noncomputable def _root_.ec65329_4070_1_772 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_767

@[reducible] noncomputable def _root_.ec65329_4070_1_773 :
    Nat :=
  ec65329_4070_1_23 ec65329_4070_1_768

@[reducible] noncomputable def _root_.ec65329_4070_1_774 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_769

@[reducible] noncomputable def _root_.ec65329_4070_1_775 :
    Nat :=
  Nat.add ec65329_4070_1_613 ec65329_4070_1_618

@[reducible] noncomputable def _root_.ec65329_4070_1_776 :
    Nat :=
  Nat.add ec65329_4070_1_624 ec65329_4070_1_628

@[reducible] noncomputable def _root_.ec65329_4070_1_777 :
    Nat :=
  Nat.add ec65329_4070_1_632 ec65329_4070_1_621

@[reducible] noncomputable def _root_.ec65329_4070_1_778 :
    Nat :=
  Nat.add ec65329_4070_1_630 ec65329_4070_1_622

@[reducible] noncomputable def _root_.ec65329_4070_1_779 :
    Nat :=
  Nat.add ec65329_4070_1_643 ec65329_4070_1_604

@[reducible] noncomputable def _root_.ec65329_4070_1_780 :
    Nat :=
  Nat.add ec65329_4070_1_647 ec65329_4070_1_601

@[reducible] noncomputable def _root_.ec65329_4070_1_781 :
    Nat :=
  Nat.add ec65329_4070_1_620 ec65329_4070_1_638

@[reducible] noncomputable def _root_.ec65329_4070_1_782 :
    Nat :=
  Nat.add ec65329_4070_1_619 ec65329_4070_1_636

@[reducible] noncomputable def _root_.ec65329_4070_1_783 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_777

@[reducible] noncomputable def _root_.ec65329_4070_1_784 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_779

@[reducible] noncomputable def _root_.ec65329_4070_1_785 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_778

@[reducible] noncomputable def _root_.ec65329_4070_1_786 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_780

@[reducible] noncomputable def _root_.ec65329_4070_1_787 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_781

@[reducible] noncomputable def _root_.ec65329_4070_1_788 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_782

@[reducible] noncomputable def _root_.ec65329_4070_1_789 :
    Nat :=
  Nat.add ec65329_4070_1_465 ec65329_4070_1_688

@[reducible] noncomputable def _root_.ec65329_4070_1_790 :
    Nat :=
  Nat.add ec65329_4070_1_711 ec65329_4070_1_410

@[reducible] noncomputable def _root_.ec65329_4070_1_792 :
    Nat :=
  Nat.add ec65329_4070_1_646 ec65329_4070_1_650

@[reducible] noncomputable def _root_.ec65329_4070_1_793 :
    Nat :=
  Nat.add ec65329_4070_1_645 ec65329_4070_1_652

@[reducible] noncomputable def _root_.ec65329_4070_1_794 :
    Nat :=
  Nat.add ec65329_4070_1_644 ec65329_4070_1_649

@[reducible] noncomputable def _root_.ec65329_4070_1_795 :
    Nat :=
  Nat.add ec65329_4070_1_706 ec65329_4070_1_479

@[reducible] noncomputable def _root_.ec65329_4070_1_798 :
    Nat :=
  ec65329_4070_1_9 ec65329_4070_1_795

@[reducible] noncomputable def _root_.ec65329_4070_1_800 :
    Nat :=
  Nat.add ec65329_4070_1_608 ec65329_4070_1_686

@[reducible] noncomputable def _root_.ec65329_4070_1_801 :
    Nat :=
  Nat.add ec65329_4070_1_738 ec65329_4070_1_445

@[reducible] noncomputable def _root_.ec65329_4070_1_802 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec65329_4070_1_800

@[reducible] noncomputable def _root_.ec65329_4070_1_803 :
    Nat :=
  Nat.add ec65329_4070_1_689 ec65329_4070_1_614

@[reducible] noncomputable def _root_.ec65329_4070_1_805 :
    Nat :=
  Nat.add ec65329_4070_1_666 ec65329_4070_1_672

@[reducible] noncomputable def _root_.ec65329_4070_1_806 :
    Nat :=
  Nat.add ec65329_4070_1_669 ec65329_4070_1_674

@[reducible] noncomputable def _root_.ec65329_4070_1_807 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_803

@[reducible] noncomputable def _root_.ec65329_4070_1_808 :
    Nat :=
  Nat.add ec65329_4070_1_605 ec65329_4070_1_705

@[reducible] noncomputable def _root_.ec65329_4070_1_809 :
    Nat :=
  Nat.add ec65329_4070_1_749 ec65329_4070_1_485

@[reducible] noncomputable def _root_.ec65329_4070_1_810 :
    Nat :=
  Nat.add ec65329_4070_1_750 ec65329_4070_1_483

@[reducible] noncomputable def _root_.ec65329_4070_1_811 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_808

@[reducible] noncomputable def _root_.ec65329_4070_1_812 :
    Nat :=
  Nat.add ec65329_4070_1_747 ec65329_4070_1_542

@[reducible] noncomputable def _root_.ec65329_4070_1_813 :
    Nat :=
  Nat.add ec65329_4070_1_748 ec65329_4070_1_557

@[reducible] noncomputable def _root_.ec65329_4070_1_814 :
    Nat :=
  Nat.add ec65329_4070_1_640 ec65329_4070_1_713

@[reducible] noncomputable def _root_.ec65329_4070_1_815 :
    Nat :=
  ec65329_4070_1_15 ec65329_4070_1_812

@[reducible] noncomputable def _root_.ec65329_4070_1_816 :
    Nat :=
  ec65329_4070_1_14 ec65329_4070_1_813

@[reducible] noncomputable def _root_.ec65329_4070_1_817 :
    Nat :=
  Nat.add ec65329_4070_1_570 ec65329_4070_1_753

@[reducible] noncomputable def _root_.ec65329_4070_1_818 :
    Nat :=
  Nat.add ec65329_4070_1_573 ec65329_4070_1_752

@[reducible] noncomputable def _root_.ec65329_4070_1_819 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec65329_4070_1_814

@[reducible] noncomputable def _root_.ec65329_4070_1_820 :
    Nat :=
  Nat.add ec65329_4070_1_719 ec65329_4070_1_648

@[reducible] noncomputable def _root_.ec65329_4070_1_821 :
    Nat :=
  ec65329_4070_1_5 ec65329_4070_1_818

@[reducible] noncomputable def _root_.ec65329_4070_1_822 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_817

@[reducible] noncomputable def _root_.ec65329_4070_1_823 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_820

@[reducible] noncomputable def _root_.ec65329_4070_1_824 :
    Nat :=
  Nat.add ec65329_4070_1_678 ec65329_4070_1_691

@[reducible] noncomputable def _root_.ec65329_4070_1_825 :
    Nat :=
  Nat.add ec65329_4070_1_637 ec65329_4070_1_739

@[reducible] noncomputable def _root_.ec65329_4070_1_826 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_825

@[reducible] noncomputable def _root_.ec65329_4070_1_827 :
    Nat :=
  Nat.add ec65329_4070_1_775 ec65329_4070_1_609

@[reducible] noncomputable def _root_.ec65329_4070_1_828 :
    Nat :=
  Nat.add ec65329_4070_1_667 ec65329_4070_1_741

@[reducible] noncomputable def _root_.ec65329_4070_1_829 :
    Nat :=
  Nat.add ec65329_4070_1_709 ec65329_4070_1_681

@[reducible] noncomputable def _root_.ec65329_4070_1_830 :
    Nat :=
  Nat.add ec65329_4070_1_665 ec65329_4070_1_740

@[reducible] noncomputable def _root_.ec65329_4070_1_831 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec65329_4070_1_828

@[reducible] noncomputable def _root_.ec65329_4070_1_832 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_830

@[reducible] noncomputable def _root_.ec65329_4070_1_833 :
    Nat :=
  ec65329_4070_1_25 ec65329_4070_1_827

@[reducible] noncomputable def _root_.ec65329_4070_1_834 :
    Nat :=
  Nat.add ec65329_4070_1_617 ec65329_4070_1_776

@[reducible] noncomputable def _root_.ec65329_4070_1_835 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_834

@[reducible] noncomputable def _root_.ec65329_4070_1_836 :
    Nat :=
  Nat.add ec65329_4070_1_759 ec65329_4070_1_668

@[reducible] noncomputable def _root_.ec65329_4070_1_837 :
    Nat :=
  Nat.add ec65329_4070_1_687 ec65329_4070_1_727

@[reducible] noncomputable def _root_.ec65329_4070_1_838 :
    Nat :=
  Nat.add ec65329_4070_1_757 ec65329_4070_1_664

@[reducible] noncomputable def _root_.ec65329_4070_1_839 :
    Nat :=
  Nat.add ec65329_4070_1_690 ec65329_4070_1_728

@[reducible] noncomputable def _root_.ec65329_4070_1_840 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_838

@[reducible] noncomputable def _root_.ec65329_4070_1_841 :
    Nat :=
  ec65329_4070_1_23 ec65329_4070_1_836

@[reducible] noncomputable def _root_.ec65329_4070_1_842 :
    Nat :=
  Nat.add ec65329_4070_1_771 ec65329_4070_1_670

@[reducible] noncomputable def _root_.ec65329_4070_1_843 :
    Nat :=
  Nat.add ec65329_4070_1_732 ec65329_4070_1_710

@[reducible] noncomputable def _root_.ec65329_4070_1_844 :
    Nat :=
  Nat.add ec65329_4070_1_792 ec65329_4070_1_639

@[reducible] noncomputable def _root_.ec65329_4070_1_845 :
    Nat :=
  Nat.add ec65329_4070_1_634 ec65329_4070_1_794

@[reducible] noncomputable def _root_.ec65329_4070_1_846 :
    Nat :=
  Nat.add ec65329_4070_1_641 ec65329_4070_1_793

@[reducible] noncomputable def _root_.ec65329_4070_1_847 :
    Nat :=
  Nat.add ec65329_4070_1_751 ec65329_4070_1_697

@[reducible] noncomputable def _root_.ec65329_4070_1_848 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_846

@[reducible] noncomputable def _root_.ec65329_4070_1_849 :
    Nat :=
  ec65329_4070_1_0 ec65329_4070_1_845

@[reducible] noncomputable def _root_.ec65329_4070_1_850 :
    Nat :=
  ec65329_4070_1_20 ec65329_4070_1_844

@[reducible] noncomputable def _root_.ec65329_4070_1_852 :
    Nat :=
  Nat.add ec65329_4070_1_735 ec65329_4070_1_761

@[reducible] noncomputable def _root_.ec65329_4070_1_853 :
    Nat :=
  Nat.add ec65329_4070_1_730 ec65329_4070_1_762

@[reducible] noncomputable def _root_.ec65329_4070_1_854 :
    Nat :=
  Nat.add ec65329_4070_1_704 ec65329_4070_1_784

@[reducible] noncomputable def _root_.ec65329_4070_1_855 :
    Nat :=
  Nat.add ec65329_4070_1_805 ec65329_4070_1_659

@[reducible] noncomputable def _root_.ec65329_4070_1_856 :
    Nat :=
  Nat.add ec65329_4070_1_806 ec65329_4070_1_663

@[reducible] noncomputable def _root_.ec65329_4070_1_857 :
    Nat :=
  Nat.add ec65329_4070_1_701 ec65329_4070_1_786

@[reducible] noncomputable def _root_.ec65329_4070_1_861 :
    Nat :=
  ec65329_4070_1_17 ec65329_4070_1_855

@[reducible] noncomputable def _root_.ec65329_4070_1_862 :
    Nat :=
  ec65329_4070_1_23 ec65329_4070_1_856

@[reducible] noncomputable def _root_.ec65329_4070_1_863 :
    Nat :=
  Nat.add ec65329_4070_1_626 ec65329_4070_1_826

@[reducible] noncomputable def _root_.ec65329_4070_1_864 :
    Nat :=
  Nat.add ec65329_4070_1_763 ec65329_4070_1_788

@[reducible] noncomputable def _root_.ec65329_4070_1_865 :
    Nat :=
  Nat.add ec65329_4070_1_787 ec65329_4070_1_764

@[reducible] noncomputable def _root_.ec65329_4070_1_866 :
    Nat :=
  Nat.add ec65329_4070_1_774 ec65329_4070_1_785

@[reducible] noncomputable def _root_.ec65329_4070_1_867 :
    Nat :=
  Nat.add ec65329_4070_1_772 ec65329_4070_1_783

@[reducible] noncomputable def _root_.ec65329_4070_1_868 :
    Nat :=
  Nat.add ec65329_4070_1_790 ec65329_4070_1_770

@[reducible] noncomputable def _root_.ec65329_4070_1_869 :
    Nat :=
  Nat.add ec65329_4070_1_720 ec65329_4070_1_822

@[reducible] noncomputable def _root_.ec65329_4070_1_870 :
    Nat :=
  Nat.add ec65329_4070_1_734 ec65329_4070_1_815

@[reducible] noncomputable def _root_.ec65329_4070_1_871 :
    Nat :=
  Nat.add ec65329_4070_1_733 ec65329_4070_1_816

@[reducible] noncomputable def _root_.ec65329_4070_1_872 :
    Nat :=
  Nat.add ec65329_4070_1_498 ec65329_4070_1_857

@[reducible] noncomputable def _root_.ec65329_4070_1_873 :
    Nat :=
  Nat.add ec65329_4070_1_497 ec65329_4070_1_854

@[reducible] noncomputable def _root_.ec65329_4070_1_875 :
    Nat :=
  Nat.add ec65329_4070_1_742 ec65329_4070_1_821

@[reducible] noncomputable def _root_.ec65329_4070_1_876 :
    Nat :=
  Nat.add ec65329_4070_1_801 ec65329_4070_1_789

@[reducible] noncomputable def _root_.ec65329_4070_1_877 :
    Nat :=
  Nat.add ec65329_4070_1_731 ec65329_4070_1_837

@[reducible] noncomputable def _root_.ec65329_4070_1_878 :
    Nat :=
  Nat.add ec65329_4070_1_811 ec65329_4070_1_802

@[reducible] noncomputable def _root_.ec65329_4070_1_880 :
    Nat :=
  Nat.add ec65329_4070_1_798 ec65329_4070_1_839

@[reducible] noncomputable def _root_.ec65329_4070_1_881 :
    Nat :=
  Nat.add ec65329_4070_1_807 ec65329_4070_1_833

@[reducible] noncomputable def _root_.ec65329_4070_1_882 :
    Nat :=
  Nat.add ec65329_4070_1_715 ec65329_4070_1_864

@[reducible] noncomputable def _root_.ec65329_4070_1_883 :
    Nat :=
  Nat.add ec65329_4070_1_716 ec65329_4070_1_865

@[reducible] noncomputable def _root_.ec65329_4070_1_884 :
    Nat :=
  Nat.add ec65329_4070_1_862 ec65329_4070_1_773

@[reducible] noncomputable def _root_.ec65329_4070_1_885 :
    Nat :=
  Nat.add ec65329_4070_1_588 ec65329_4070_1_878

@[reducible] noncomputable def _root_.ec65329_4070_1_886 :
    Nat :=
  Nat.add ec65329_4070_1_703 ec65329_4070_1_870

@[reducible] noncomputable def _root_.ec65329_4070_1_887 :
    Nat :=
  Nat.add ec65329_4070_1_702 ec65329_4070_1_871

@[reducible] noncomputable def _root_.ec65329_4070_1_888 :
    Nat :=
  Nat.add ec65329_4070_1_823 ec65329_4070_1_850

@[reducible] noncomputable def _root_.ec65329_4070_1_889 :
    Nat :=
  Nat.add ec65329_4070_1_831 ec65329_4070_1_840

@[reducible] noncomputable def _root_.ec65329_4070_1_890 :
    Nat :=
  Nat.add ec65329_4070_1_848 ec65329_4070_1_832

@[reducible] noncomputable def _root_.ec65329_4070_1_891 :
    Nat :=
  Nat.add ec65329_4070_1_861 ec65329_4070_1_842

@[reducible] noncomputable def _root_.ec65329_4070_1_892 :
    Nat :=
  Nat.add ec65329_4070_1_810 ec65329_4070_1_873

@[reducible] noncomputable def _root_.ec65329_4070_1_893 :
    Nat :=
  Nat.add ec65329_4070_1_809 ec65329_4070_1_872

@[reducible] noncomputable def _root_.ec65329_4070_1_894 :
    Nat :=
  Nat.add ec65329_4070_1_835 ec65329_4070_1_863

@[reducible] noncomputable def _root_.ec65329_4070_1_895 :
    Nat :=
  Nat.add ec65329_4070_1_843 ec65329_4070_1_877

@[reducible] noncomputable def _root_.ec65329_4070_1_896 :
    Nat :=
  Nat.add ec65329_4070_1_824 ec65329_4070_1_880

@[reducible] noncomputable def _root_.ec65329_4070_1_897 :
    Nat :=
  Nat.add ec65329_4070_1_765 ec65329_4070_1_890

@[reducible] noncomputable def _root_.ec65329_4070_1_898 :
    Nat :=
  Nat.add ec65329_4070_1_829 ec65329_4070_1_881

@[reducible] noncomputable def _root_.ec65329_4070_1_899 :
    Nat :=
  Nat.add ec65329_4070_1_819 ec65329_4070_1_888

@[reducible] noncomputable def _root_.ec65329_4070_1_900 :
    Nat :=
  Nat.add ec65329_4070_1_841 ec65329_4070_1_884

@[reducible] noncomputable def _root_.ec65329_4070_1_901 :
    Nat :=
  Nat.add ec65329_4070_1_853 ec65329_4070_1_882

@[reducible] noncomputable def _root_.ec65329_4070_1_902 :
    Nat :=
  Nat.add ec65329_4070_1_852 ec65329_4070_1_883

@[reducible] noncomputable def _root_.ec65329_4070_1_903 :
    Nat :=
  Nat.add ec65329_4070_1_849 ec65329_4070_1_889

@[reducible] noncomputable def _root_.ec65329_4070_1_904 :
    Nat :=
  Nat.add ec65329_4070_1_866 ec65329_4070_1_887

@[reducible] noncomputable def _root_.ec65329_4070_1_905 :
    Nat :=
  Nat.add ec65329_4070_1_867 ec65329_4070_1_886

@[reducible] noncomputable def _root_.ec65329_4070_1_906 :
    Nat :=
  Nat.add ec65329_4070_1_869 ec65329_4070_1_885

@[reducible] noncomputable def _root_.ec65329_4070_1_907 :
    Nat :=
  Nat.add ec65329_4070_1_847 ec65329_4070_1_894

@[reducible] noncomputable def _root_.ec65329_4070_1_908 :
    Nat :=
  Nat.add ec65329_4070_1_868 ec65329_4070_1_896

@[reducible] noncomputable def _root_.ec65329_4070_1_909 :
    Nat :=
  Nat.add ec65329_4070_1_876 ec65329_4070_1_895

@[reducible] noncomputable def _root_.ec65329_4070_1_910 :
    Nat :=
  Nat.add ec65329_4070_1_875 ec65329_4070_1_899

@[reducible] noncomputable def _root_.ec65329_4070_1_911 :
    Nat :=
  Nat.add ec65329_4070_1_903 ec65329_4070_1_891

@[reducible] noncomputable def _root_.ec65329_4070_1_912 :
    Nat :=
  Nat.add ec65329_4070_1_893 ec65329_4070_1_905

@[reducible] noncomputable def _root_.ec65329_4070_1_913 :
    Nat :=
  Nat.add ec65329_4070_1_892 ec65329_4070_1_904

@[reducible] noncomputable def _root_.ec65329_4070_1_914 :
    Nat :=
  Nat.add ec65329_4070_1_897 ec65329_4070_1_900

@[reducible] noncomputable def _root_.ec65329_4070_1_915 :
    Nat :=
  Nat.add ec65329_4070_1_898 ec65329_4070_1_906

@[reducible] noncomputable def _root_.ec65329_4070_1_916 :
    Nat :=
  Nat.add ec65329_4070_1_910 ec65329_4070_1_907

@[reducible] noncomputable def _root_.ec65329_4070_1_917 :
    Nat :=
  Nat.add ec65329_4070_1_902 ec65329_4070_1_911

@[reducible] noncomputable def _root_.ec65329_4070_1_918 :
    Nat :=
  Nat.add ec65329_4070_1_901 ec65329_4070_1_914

@[reducible] noncomputable def _root_.ec65329_4298_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_6 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_7 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec65329_4298_1_9

@[reducible] noncomputable def _root_.ec65329_4298_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_4298_1_2

@[reducible] noncomputable def _root_.ec65329_4298_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_4298_1_11

@[reducible] noncomputable def _root_.ec65329_4298_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) ec65329_4298_1_0

@[reducible] noncomputable def _root_.ec65329_4298_1_29 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_4298_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_4298_1_11

@[reducible] noncomputable def _root_.ec65329_4298_1_30 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) ec65329_4298_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) ec65329_4298_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) ec65329_4298_1_3

@[reducible] noncomputable def _root_.ec65329_4298_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) ec65329_4298_1_3

@[reducible] noncomputable def _root_.ec65329_4298_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_4

@[reducible] noncomputable def _root_.ec65329_4298_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_24

@[reducible] noncomputable def _root_.ec65329_4298_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_31

@[reducible] noncomputable def _root_.ec65329_4298_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_24

@[reducible] noncomputable def _root_.ec65329_4298_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_31

@[reducible] noncomputable def _root_.ec65329_4298_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_28

@[reducible] noncomputable def _root_.ec65329_4298_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_28

@[reducible] noncomputable def _root_.ec65329_4298_1_43 :
    Nat :=
  ec65329_4298_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_45 :
    Nat :=
  ec65329_4298_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_46 :
    Nat :=
  ec65329_4298_1_36 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_4298_1_27

@[reducible] noncomputable def _root_.ec65329_4298_1_48 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) ec65329_4298_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4100) ec65329_4298_1_31

@[reducible] noncomputable def _root_.ec65329_4298_1_49 :
    Nat :=
  ec65329_4298_1_42 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec65329_4298_1_22

@[reducible] noncomputable def _root_.ec65329_4298_1_52 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec65329_4298_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_4298_1_27

@[reducible] noncomputable def _root_.ec65329_4298_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_33

@[reducible] noncomputable def _root_.ec65329_4298_1_55 :
    Nat :=
  ec65329_4298_1_37 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_47

@[reducible] noncomputable def _root_.ec65329_4298_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_47

@[reducible] noncomputable def _root_.ec65329_4298_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_54

@[reducible] noncomputable def _root_.ec65329_4298_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_45

@[reducible] noncomputable def _root_.ec65329_4298_1_65 :
    Nat :=
  ec65329_4298_1_39 ec65329_4298_1_2

@[reducible] noncomputable def _root_.ec65329_4298_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec65329_4298_1_50

@[reducible] noncomputable def _root_.ec65329_4298_1_67 :
    Nat :=
  ec65329_4298_1_60 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_69 :
    Nat :=
  ec65329_4298_1_37 ec65329_4298_1_3

@[reducible] noncomputable def _root_.ec65329_4298_1_71 :
    Nat :=
  ec65329_4298_1_42 ec65329_4298_1_0

@[reducible] noncomputable def _root_.ec65329_4298_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_4298_1_47

@[reducible] noncomputable def _root_.ec65329_4298_1_75 :
    Nat :=
  ec65329_4298_1_61 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_76 :
    Nat :=
  Nat.mul (nat_lit 1024) ec65329_4298_1_55

@[reducible] noncomputable def _root_.ec65329_4298_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_43

@[reducible] noncomputable def _root_.ec65329_4298_1_78 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4298_1_46

@[reducible] noncomputable def _root_.ec65329_4298_1_79 :
    Nat :=
  ec65329_4298_1_41 ec65329_4298_1_0

@[reducible] noncomputable def _root_.ec65329_4298_1_80 :
    Nat :=
  ec65329_4298_1_40 ec65329_4298_1_3

@[reducible] noncomputable def _root_.ec65329_4298_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_66

@[reducible] noncomputable def _root_.ec65329_4298_1_84 :
    Nat → Nat :=
  Nat.add ec65329_4298_1_75

@[reducible] noncomputable def _root_.ec65329_4298_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_66

@[reducible] noncomputable def _root_.ec65329_4298_1_86 :
    Nat :=
  ec65329_4298_1_61 ec65329_4298_1_11

@[reducible] noncomputable def _root_.ec65329_4298_1_87 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_80

@[reducible] noncomputable def _root_.ec65329_4298_1_88 :
    Nat :=
  ec65329_4298_1_60 ec65329_4298_1_11

@[reducible] noncomputable def _root_.ec65329_4298_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_63

@[reducible] noncomputable def _root_.ec65329_4298_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def _root_.ec65329_4298_1_91 :
    Nat :=
  Nat.mul (nat_lit 64) ec65329_4298_1_79

@[reducible] noncomputable def _root_.ec65329_4298_1_92 :
    Nat :=
  Nat.mul (nat_lit 1024) ec65329_4298_1_69

@[reducible] noncomputable def _root_.ec65329_4298_1_93 :
    Nat :=
  ec65329_4298_1_82 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_94 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_71

@[reducible] noncomputable def _root_.ec65329_4298_1_95 :
    Nat :=
  ec65329_4298_1_85 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_96 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_67

@[reducible] noncomputable def _root_.ec65329_4298_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec65329_4298_1_6 ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec65329_4298_1_98 :
    Nat → Nat :=
  Nat.add ec65329_4298_1_96

@[reducible] noncomputable def _root_.ec65329_4298_1_100 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec65329_4298_1_77

@[reducible] noncomputable def _root_.ec65329_4298_1_101 :
    Nat :=
  ec65329_4298_1_5 ec65329_4298_1_64

@[reducible] noncomputable def _root_.ec65329_4298_1_102 :
    Nat :=
  ec65329_4298_1_61 ec65329_4298_1_27

@[reducible] noncomputable def _root_.ec65329_4298_1_103 :
    Nat :=
  ec65329_4298_1_85 ec65329_4298_1_9

@[reducible] noncomputable def _root_.ec65329_4298_1_104 :
    Nat :=
  ec65329_4298_1_82 ec65329_4298_1_9

@[reducible] noncomputable def _root_.ec65329_4298_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_89

@[reducible] noncomputable def _root_.ec65329_4298_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_88

@[reducible] noncomputable def _root_.ec65329_4298_1_107 :
    Nat :=
  ec65329_4298_1_60 ec65329_4298_1_27

@[reducible] noncomputable def _root_.ec65329_4298_1_108 :
    Nat :=
  ec65329_4298_1_5 ec65329_4298_1_87

@[reducible] noncomputable def _root_.ec65329_4298_1_109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec65329_4298_1_94

@[reducible] noncomputable def _root_.ec65329_4298_1_110 :
    Nat :=
  ec65329_4298_1_82 ec65329_4298_1_22

@[reducible] noncomputable def _root_.ec65329_4298_1_111 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_107

@[reducible] noncomputable def _root_.ec65329_4298_1_112 :
    Nat :=
  ec65329_4298_1_85 ec65329_4298_1_22

@[reducible] noncomputable def _root_.ec65329_4298_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_105

@[reducible] noncomputable def _root_.ec65329_4298_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_113

@[reducible] noncomputable def _root_.ec65329_4298_1_115 :
    Nat :=
  ec65329_4298_1_85 ec65329_4298_1_50

@[reducible] noncomputable def _root_.ec65329_4298_1_117 :
    Nat :=
  Nat.add ec65329_4298_1_78 ec65329_4298_1_65

@[reducible] noncomputable def _root_.ec65329_4298_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_114

@[reducible] noncomputable def _root_.ec65329_4298_1_120 :
    Nat :=
  Nat.add ec65329_4298_1_76 ec65329_4298_1_80

@[reducible] noncomputable def _root_.ec65329_4298_1_121 :
    Nat :=
  Nat.add ec65329_4298_1_91 ec65329_4298_1_49

@[reducible] noncomputable def _root_.ec65329_4298_1_122 :
    Nat :=
  Nat.add ec65329_4298_1_92 ec65329_4298_1_45

@[reducible] noncomputable def _root_.ec65329_4298_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_119

@[reducible] noncomputable def _root_.ec65329_4298_1_127 :
    Nat :=
  ec65329_4298_1_84 ec65329_4298_1_86

@[reducible] noncomputable def _root_.ec65329_4298_1_128 :
    Nat :=
  ec65329_4298_1_84 ec65329_4298_1_102

@[reducible] noncomputable def _root_.ec65329_4298_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_124

@[reducible] noncomputable def _root_.ec65329_4298_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_129

@[reducible] noncomputable def _root_.ec65329_4298_1_132 :
    Nat :=
  Nat.add ec65329_4298_1_93 ec65329_4298_1_104

@[reducible] noncomputable def _root_.ec65329_4298_1_133 :
    Nat :=
  Nat.add ec65329_4298_1_95 ec65329_4298_1_110

@[reducible] noncomputable def _root_.ec65329_4298_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_131

@[reducible] noncomputable def _root_.ec65329_4298_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_134

@[reducible] noncomputable def _root_.ec65329_4298_1_136 :
    Nat :=
  Nat.add ec65329_4298_1_103 ec65329_4298_1_110

@[reducible] noncomputable def _root_.ec65329_4298_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_135

@[reducible] noncomputable def _root_.ec65329_4298_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_137

@[reducible] noncomputable def _root_.ec65329_4298_1_139 :
    Nat :=
  Nat.add ec65329_4298_1_128 ec65329_4298_1_88

@[reducible] noncomputable def _root_.ec65329_4298_1_140 :
    Nat :=
  Nat.add ec65329_4298_1_127 ec65329_4298_1_107

@[reducible] noncomputable def _root_.ec65329_4298_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_138

@[reducible] noncomputable def _root_.ec65329_4298_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec65329_4298_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec65329_4298_1_2 ec65329_4298_1_116 ec65329_4298_1_90

@[reducible] noncomputable def _root_.ec65329_4298_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_141

@[reducible] noncomputable def _root_.ec65329_4298_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_143

@[reducible] noncomputable def _root_.ec65329_4298_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_144

@[reducible] noncomputable def _root_.ec65329_4298_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142

@[reducible] noncomputable def _root_.ec65329_4298_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_145

@[reducible] noncomputable def _root_.ec65329_4298_1_151 :
    Nat :=
  Nat.add ec65329_4298_1_115 ec65329_4298_1_132

@[reducible] noncomputable def _root_.ec65329_4298_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_150

@[reducible] noncomputable def _root_.ec65329_4298_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_152

@[reducible] noncomputable def _root_.ec65329_4298_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_153

@[reducible] noncomputable def _root_.ec65329_4298_1_155 :
    Nat :=
  Nat.add ec65329_4298_1_106 ec65329_4298_1_140

@[reducible] noncomputable def _root_.ec65329_4298_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_154

@[reducible] noncomputable def _root_.ec65329_4298_1_157 :
    Nat :=
  Nat.add ec65329_4298_1_111 ec65329_4298_1_139

@[reducible] noncomputable def _root_.ec65329_4298_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_156

@[reducible] noncomputable def _root_.ec65329_4298_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_158

@[reducible] noncomputable def _root_.ec65329_4298_1_161 :
    Nat :=
  Nat.add ec65329_4298_1_133 ec65329_4298_1_136

@[reducible] noncomputable def _root_.ec65329_4298_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_159

@[reducible] noncomputable def _root_.ec65329_4298_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_162

@[reducible] noncomputable def _root_.ec65329_4298_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_163

@[reducible] noncomputable def _root_.ec65329_4298_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_164

@[reducible] noncomputable def _root_.ec65329_4298_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_165

@[reducible] noncomputable def _root_.ec65329_4298_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_166

@[reducible] noncomputable def _root_.ec65329_4298_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_167

@[reducible] noncomputable def _root_.ec65329_4298_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_168

@[reducible] noncomputable def _root_.ec65329_4298_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 937936) ec65329_4298_1_169

@[reducible] noncomputable def _root_.ec65329_4298_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_170

@[reducible] noncomputable def _root_.ec65329_4298_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_170

@[reducible] noncomputable def _root_.ec65329_4298_1_173 :
    Nat :=
  ec65329_4298_1_172 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_174 :
    Nat :=
  ec65329_4298_1_171 (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_175 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_4

@[reducible] noncomputable def _root_.ec65329_4298_1_176 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_4

@[reducible] noncomputable def _root_.ec65329_4298_1_177 :
    Nat :=
  Nat.add (nat_lit 0) ec65329_4298_1_175

@[reducible] noncomputable def _root_.ec65329_4298_1_178 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_33

@[reducible] noncomputable def _root_.ec65329_4298_1_179 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_33

@[reducible] noncomputable def _root_.ec65329_4298_1_180 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_54

@[reducible] noncomputable def _root_.ec65329_4298_1_181 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_54

@[reducible] noncomputable def _root_.ec65329_4298_1_182 :
    Nat :=
  ec65329_4298_1_13 ec65329_4298_1_177

@[reducible] noncomputable def _root_.ec65329_4298_1_183 :
    Nat :=
  Nat.mul (nat_lit 1) ec65329_4298_1_180

@[reducible] noncomputable def _root_.ec65329_4298_1_184 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_63

@[reducible] noncomputable def _root_.ec65329_4298_1_185 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_63

@[reducible] noncomputable def _root_.ec65329_4298_1_186 :
    Nat :=
  Nat.mul (nat_lit 594) ec65329_4298_1_181

@[reducible] noncomputable def _root_.ec65329_4298_1_187 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_89

@[reducible] noncomputable def _root_.ec65329_4298_1_188 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_89

@[reducible] noncomputable def _root_.ec65329_4298_1_189 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_105

@[reducible] noncomputable def _root_.ec65329_4298_1_190 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_105

@[reducible] noncomputable def _root_.ec65329_4298_1_191 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_113

@[reducible] noncomputable def _root_.ec65329_4298_1_192 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_113

@[reducible] noncomputable def _root_.ec65329_4298_1_193 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_114

@[reducible] noncomputable def _root_.ec65329_4298_1_194 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_114

@[reducible] noncomputable def _root_.ec65329_4298_1_195 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_119

@[reducible] noncomputable def _root_.ec65329_4298_1_196 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_119

@[reducible] noncomputable def _root_.ec65329_4298_1_197 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_124

@[reducible] noncomputable def _root_.ec65329_4298_1_198 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_124

@[reducible] noncomputable def _root_.ec65329_4298_1_199 :
    Nat :=
  Nat.mul (nat_lit 3) ec65329_4298_1_198

@[reducible] noncomputable def _root_.ec65329_4298_1_200 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_129

@[reducible] noncomputable def _root_.ec65329_4298_1_201 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_129

@[reducible] noncomputable def _root_.ec65329_4298_1_202 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_131

@[reducible] noncomputable def _root_.ec65329_4298_1_203 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_131

@[reducible] noncomputable def _root_.ec65329_4298_1_204 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_134

@[reducible] noncomputable def _root_.ec65329_4298_1_205 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_134

@[reducible] noncomputable def _root_.ec65329_4298_1_206 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_135

@[reducible] noncomputable def _root_.ec65329_4298_1_207 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_135

@[reducible] noncomputable def _root_.ec65329_4298_1_208 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_137

@[reducible] noncomputable def _root_.ec65329_4298_1_209 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_137

@[reducible] noncomputable def _root_.ec65329_4298_1_210 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_138

@[reducible] noncomputable def _root_.ec65329_4298_1_211 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_138

@[reducible] noncomputable def _root_.ec65329_4298_1_212 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_141

@[reducible] noncomputable def _root_.ec65329_4298_1_213 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_141

@[reducible] noncomputable def _root_.ec65329_4298_1_214 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_143

@[reducible] noncomputable def _root_.ec65329_4298_1_215 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_143

@[reducible] noncomputable def _root_.ec65329_4298_1_216 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_144

@[reducible] noncomputable def _root_.ec65329_4298_1_217 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_144

@[reducible] noncomputable def _root_.ec65329_4298_1_218 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4298_1_216

@[reducible] noncomputable def _root_.ec65329_4298_1_219 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_145

@[reducible] noncomputable def _root_.ec65329_4298_1_220 :
    Nat :=
  Nat.mul (nat_lit 256) ec65329_4298_1_217

@[reducible] noncomputable def _root_.ec65329_4298_1_221 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_145

@[reducible] noncomputable def _root_.ec65329_4298_1_223 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_150

@[reducible] noncomputable def _root_.ec65329_4298_1_224 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_150

@[reducible] noncomputable def _root_.ec65329_4298_1_225 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_152

@[reducible] noncomputable def _root_.ec65329_4298_1_226 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_152

@[reducible] noncomputable def _root_.ec65329_4298_1_227 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_153

@[reducible] noncomputable def _root_.ec65329_4298_1_228 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_153

@[reducible] noncomputable def _root_.ec65329_4298_1_229 :
    Nat :=
  Nat.mul (nat_lit 4) ec65329_4298_1_228

@[reducible] noncomputable def _root_.ec65329_4298_1_230 :
    Nat :=
  Nat.mul (nat_lit 100) ec65329_4298_1_227

@[reducible] noncomputable def _root_.ec65329_4298_1_231 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4298_1_228

@[reducible] noncomputable def _root_.ec65329_4298_1_232 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_154

@[reducible] noncomputable def _root_.ec65329_4298_1_233 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_154

@[reducible] noncomputable def _root_.ec65329_4298_1_234 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_156

@[reducible] noncomputable def _root_.ec65329_4298_1_235 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_156

@[reducible] noncomputable def _root_.ec65329_4298_1_236 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_158

@[reducible] noncomputable def _root_.ec65329_4298_1_237 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_158

@[reducible] noncomputable def _root_.ec65329_4298_1_238 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_159

@[reducible] noncomputable def _root_.ec65329_4298_1_239 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_159

@[reducible] noncomputable def _root_.ec65329_4298_1_240 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_162

@[reducible] noncomputable def _root_.ec65329_4298_1_241 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_162

@[reducible] noncomputable def _root_.ec65329_4298_1_242 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_163

@[reducible] noncomputable def _root_.ec65329_4298_1_243 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_163

@[reducible] noncomputable def _root_.ec65329_4298_1_244 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_164

@[reducible] noncomputable def _root_.ec65329_4298_1_245 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_164

@[reducible] noncomputable def _root_.ec65329_4298_1_246 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_165

@[reducible] noncomputable def _root_.ec65329_4298_1_247 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_165

@[reducible] noncomputable def _root_.ec65329_4298_1_248 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_166

@[reducible] noncomputable def _root_.ec65329_4298_1_249 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_166

@[reducible] noncomputable def _root_.ec65329_4298_1_250 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_167

@[reducible] noncomputable def _root_.ec65329_4298_1_251 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_167

@[reducible] noncomputable def _root_.ec65329_4298_1_252 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_168

@[reducible] noncomputable def _root_.ec65329_4298_1_253 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_168

@[reducible] noncomputable def _root_.ec65329_4298_1_254 :
    Nat → Nat :=
  Nat.add ec65329_4298_1_253

@[reducible] noncomputable def _root_.ec65329_4298_1_255 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4298_1_253

@[reducible] noncomputable def _root_.ec65329_4298_1_256 :
    Nat :=
  ec65329_4298_1_171 ec65329_4298_1_169

@[reducible] noncomputable def _root_.ec65329_4298_1_257 :
    Nat :=
  ec65329_4298_1_172 ec65329_4298_1_169

@[reducible] noncomputable def _root_.ec65329_4298_1_258 :
    Nat :=
  Nat.mul (nat_lit 6) ec65329_4298_1_257

@[reducible] noncomputable def _root_.ec65329_4298_1_259 :
    Nat :=
  Nat.mul (nat_lit 2) ec65329_4298_1_256

@[reducible] noncomputable def _root_.ec65329_4298_1_260 :
    Nat :=
  Nat.mul (nat_lit 10) ec65329_4298_1_257

@[reducible] noncomputable def _root_.ec65329_4298_1_261 :
    Nat :=
  Nat.add ec65329_4298_1_176 ec65329_4298_1_180

@[reducible] noncomputable def _root_.ec65329_4298_1_262 :
    Nat :=
  ec65329_4298_1_13 ec65329_4298_1_261

@[reducible] noncomputable def _root_.ec65329_4298_1_263 :
    Nat :=
  Nat.add ec65329_4298_1_178 ec65329_4298_1_183

@[reducible] noncomputable def _root_.ec65329_4298_1_264 :
    Nat :=
  Nat.add ec65329_4298_1_179 ec65329_4298_1_192

@[reducible] noncomputable def _root_.ec65329_4298_1_265 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_264

@[reducible] noncomputable def _root_.ec65329_4298_1_266 :
    Nat :=
  Nat.add ec65329_4298_1_189 ec65329_4298_1_193

@[reducible] noncomputable def _root_.ec65329_4298_1_267 :
    Nat :=
  Nat.add ec65329_4298_1_184 ec65329_4298_1_197

@[reducible] noncomputable def _root_.ec65329_4298_1_268 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_266

@[reducible] noncomputable def _root_.ec65329_4298_1_269 :
    Nat :=
  Nat.add ec65329_4298_1_196 ec65329_4298_1_197

@[reducible] noncomputable def _root_.ec65329_4298_1_270 :
    Nat :=
  Nat.add ec65329_4298_1_199 ec65329_4298_1_201

@[reducible] noncomputable def _root_.ec65329_4298_1_271 :
    Nat :=
  Nat.add ec65329_4298_1_200 ec65329_4298_1_202

@[reducible] noncomputable def _root_.ec65329_4298_1_272 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_270

@[reducible] noncomputable def _root_.ec65329_4298_1_273 :
    Nat :=
  Nat.add ec65329_4298_1_186 ec65329_4298_1_220

@[reducible] noncomputable def _root_.ec65329_4298_1_274 :
    Nat :=
  Nat.add ec65329_4298_1_173 ec65329_4298_1_233

@[reducible] noncomputable def _root_.ec65329_4298_1_275 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_271

@[reducible] noncomputable def _root_.ec65329_4298_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 84)) ec65329_4298_1_273

@[reducible] noncomputable def _root_.ec65329_4298_1_277 :
    Nat :=
  Nat.add ec65329_4298_1_185 ec65329_4298_1_229

@[reducible] noncomputable def _root_.ec65329_4298_1_278 :
    Nat :=
  Nat.add ec65329_4298_1_211 ec65329_4298_1_204

@[reducible] noncomputable def _root_.ec65329_4298_1_279 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_277

@[reducible] noncomputable def _root_.ec65329_4298_1_280 :
    Nat :=
  ec65329_4298_1_12 ec65329_4298_1_278

@[reducible] noncomputable def _root_.ec65329_4298_1_281 :
    Nat :=
  Nat.add ec65329_4298_1_209 ec65329_4298_1_212

@[reducible] noncomputable def _root_.ec65329_4298_1_282 :
    Nat :=
  Nat.add ec65329_4298_1_195 ec65329_4298_1_231

@[reducible] noncomputable def _root_.ec65329_4298_1_283 :
    Nat :=
  Nat.add ec65329_4298_1_206 ec65329_4298_1_219

@[reducible] noncomputable def _root_.ec65329_4298_1_284 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_282

@[reducible] noncomputable def _root_.ec65329_4298_1_285 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_283

@[reducible] noncomputable def _root_.ec65329_4298_1_286 :
    Nat :=
  Nat.add ec65329_4298_1_203 ec65329_4298_1_232

@[reducible] noncomputable def _root_.ec65329_4298_1_287 :
    Nat :=
  Nat.add ec65329_4298_1_205 ec65329_4298_1_228

@[reducible] noncomputable def _root_.ec65329_4298_1_288 :
    Nat :=
  ec65329_4298_1_12 ec65329_4298_1_287

@[reducible] noncomputable def _root_.ec65329_4298_1_289 :
    Nat :=
  Nat.add ec65329_4298_1_218 ec65329_4298_1_215

@[reducible] noncomputable def _root_.ec65329_4298_1_290 :
    Nat :=
  Nat.add ec65329_4298_1_181 ec65329_4298_1_257

@[reducible] noncomputable def _root_.ec65329_4298_1_291 :
    Nat :=
  Nat.add ec65329_4298_1_230 ec65329_4298_1_208

@[reducible] noncomputable def _root_.ec65329_4298_1_292 :
    Nat :=
  ec65329_4298_1_254 ec65329_4298_1_187

@[reducible] noncomputable def _root_.ec65329_4298_1_293 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19711)) ec65329_4298_1_290

@[reducible] noncomputable def _root_.ec65329_4298_1_294 :
    Nat :=
  ec65329_4298_1_12 ec65329_4298_1_289

@[reducible] noncomputable def _root_.ec65329_4298_1_295 :
    Nat :=
  ec65329_4298_1_254 ec65329_4298_1_190

@[reducible] noncomputable def _root_.ec65329_4298_1_296 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_291

@[reducible] noncomputable def _root_.ec65329_4298_1_297 :
    Nat :=
  Nat.add ec65329_4298_1_224 ec65329_4298_1_226

@[reducible] noncomputable def _root_.ec65329_4298_1_298 :
    Nat :=
  Nat.add ec65329_4298_1_235 ec65329_4298_1_237

@[reducible] noncomputable def _root_.ec65329_4298_1_299 :
    Nat :=
  Nat.add ec65329_4298_1_174 ec65329_4298_1_267

@[reducible] noncomputable def _root_.ec65329_4298_1_300 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_299

@[reducible] noncomputable def _root_.ec65329_4298_1_301 :
    Nat :=
  Nat.add ec65329_4298_1_259 ec65329_4298_1_214

@[reducible] noncomputable def _root_.ec65329_4298_1_302 :
    Nat :=
  Nat.add ec65329_4298_1_239 ec65329_4298_1_240

@[reducible] noncomputable def _root_.ec65329_4298_1_303 :
    Nat :=
  Nat.add ec65329_4298_1_249 ec65329_4298_1_228

@[reducible] noncomputable def _root_.ec65329_4298_1_304 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_303

@[reducible] noncomputable def _root_.ec65329_4298_1_305 :
    Nat :=
  Nat.add ec65329_4298_1_252 ec65329_4298_1_228

@[reducible] noncomputable def _root_.ec65329_4298_1_306 :
    Nat :=
  Nat.add ec65329_4298_1_237 ec65329_4298_1_247

@[reducible] noncomputable def _root_.ec65329_4298_1_307 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767)) ec65329_4298_1_305

@[reducible] noncomputable def _root_.ec65329_4298_1_308 :
    Nat :=
  Nat.add ec65329_4298_1_243 ec65329_4298_1_245

@[reducible] noncomputable def _root_.ec65329_4298_1_309 :
    Nat :=
  Nat.add ec65329_4298_1_242 ec65329_4298_1_255

@[reducible] noncomputable def _root_.ec65329_4298_1_310 :
    Nat :=
  Nat.add ec65329_4298_1_248 ec65329_4298_1_251

@[reducible] noncomputable def _root_.ec65329_4298_1_311 :
    Nat :=
  Nat.add ec65329_4298_1_194 ec65329_4298_1_269

@[reducible] noncomputable def _root_.ec65329_4298_1_312 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_309

@[reducible] noncomputable def _root_.ec65329_4298_1_313 :
    Nat :=
  Nat.add ec65329_4298_1_244 ec65329_4298_1_260

@[reducible] noncomputable def _root_.ec65329_4298_1_314 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_311

@[reducible] noncomputable def _root_.ec65329_4298_1_315 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_313

@[reducible] noncomputable def _root_.ec65329_4298_1_316 :
    Nat :=
  Nat.add ec65329_4298_1_250 ec65329_4298_1_258

@[reducible] noncomputable def _root_.ec65329_4298_1_317 :
    Nat :=
  Nat.add ec65329_4298_1_236 ec65329_4298_1_263

@[reducible] noncomputable def _root_.ec65329_4298_1_318 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_316

@[reducible] noncomputable def _root_.ec65329_4298_1_319 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_317

@[reducible] noncomputable def _root_.ec65329_4298_1_320 :
    Nat :=
  Nat.add ec65329_4298_1_188 ec65329_4298_1_295

@[reducible] noncomputable def _root_.ec65329_4298_1_321 :
    Nat :=
  Nat.add ec65329_4298_1_191 ec65329_4298_1_292

@[reducible] noncomputable def _root_.ec65329_4298_1_322 :
    Nat :=
  Nat.add ec65329_4298_1_281 ec65329_4298_1_207

@[reducible] noncomputable def _root_.ec65329_4298_1_323 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_320

@[reducible] noncomputable def _root_.ec65329_4298_1_324 :
    Nat :=
  ec65329_4298_1_10 ec65329_4298_1_321

@[reducible] noncomputable def _root_.ec65329_4298_1_325 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_322

@[reducible] noncomputable def _root_.ec65329_4298_1_326 :
    Nat :=
  Nat.add ec65329_4298_1_286 ec65329_4298_1_213

@[reducible] noncomputable def _root_.ec65329_4298_1_327 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_326

@[reducible] noncomputable def _root_.ec65329_4298_1_328 :
    Nat :=
  Nat.add ec65329_4298_1_246 ec65329_4298_1_274

@[reducible] noncomputable def _root_.ec65329_4298_1_329 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_328

@[reducible] noncomputable def _root_.ec65329_4298_1_330 :
    Nat :=
  Nat.add ec65329_4298_1_307 ec65329_4298_1_182

@[reducible] noncomputable def _root_.ec65329_4298_1_331 :
    Nat :=
  Nat.add ec65329_4298_1_221 ec65329_4298_1_297

@[reducible] noncomputable def _root_.ec65329_4298_1_332 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_331

@[reducible] noncomputable def _root_.ec65329_4298_1_333 :
    Nat :=
  Nat.add ec65329_4298_1_262 ec65329_4298_1_272

@[reducible] noncomputable def _root_.ec65329_4298_1_334 :
    Nat :=
  Nat.add ec65329_4298_1_301 ec65329_4298_1_210

@[reducible] noncomputable def _root_.ec65329_4298_1_335 :
    Nat :=
  ec65329_4298_1_12 ec65329_4298_1_334

@[reducible] noncomputable def _root_.ec65329_4298_1_336 :
    Nat :=
  Nat.add ec65329_4298_1_223 ec65329_4298_1_298

@[reducible] noncomputable def _root_.ec65329_4298_1_337 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_336

@[reducible] noncomputable def _root_.ec65329_4298_1_338 :
    Nat :=
  Nat.add ec65329_4298_1_225 ec65329_4298_1_302

@[reducible] noncomputable def _root_.ec65329_4298_1_339 :
    Nat :=
  Nat.add ec65329_4298_1_279 ec65329_4298_1_265

@[reducible] noncomputable def _root_.ec65329_4298_1_340 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_338

@[reducible] noncomputable def _root_.ec65329_4298_1_341 :
    Nat :=
  Nat.add ec65329_4298_1_234 ec65329_4298_1_308

@[reducible] noncomputable def _root_.ec65329_4298_1_342 :
    Nat :=
  Nat.add ec65329_4298_1_241 ec65329_4298_1_306

@[reducible] noncomputable def _root_.ec65329_4298_1_343 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_341

@[reducible] noncomputable def _root_.ec65329_4298_1_344 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_342

@[reducible] noncomputable def _root_.ec65329_4298_1_345 :
    Nat :=
  Nat.add ec65329_4298_1_238 ec65329_4298_1_310

@[reducible] noncomputable def _root_.ec65329_4298_1_346 :
    Nat :=
  ec65329_4298_1_1 ec65329_4298_1_345

@[reducible] noncomputable def _root_.ec65329_4298_1_347 :
    Nat :=
  Nat.add ec65329_4298_1_276 ec65329_4298_1_288

@[reducible] noncomputable def _root_.ec65329_4298_1_348 :
    Nat :=
  Nat.add ec65329_4298_1_304 ec65329_4298_1_268

@[reducible] noncomputable def _root_.ec65329_4298_1_349 :
    Nat :=
  Nat.add ec65329_4298_1_284 ec65329_4298_1_296

@[reducible] noncomputable def _root_.ec65329_4298_1_350 :
    Nat :=
  Nat.add ec65329_4298_1_275 ec65329_4298_1_314

@[reducible] noncomputable def _root_.ec65329_4298_1_351 :
    Nat :=
  Nat.add ec65329_4298_1_318 ec65329_4298_1_293

@[reducible] noncomputable def _root_.ec65329_4298_1_352 :
    Nat :=
  Nat.add ec65329_4298_1_324 ec65329_4298_1_285

@[reducible] noncomputable def _root_.ec65329_4298_1_353 :
    Nat :=
  Nat.add ec65329_4298_1_312 ec65329_4298_1_315

@[reducible] noncomputable def _root_.ec65329_4298_1_354 :
    Nat :=
  Nat.add ec65329_4298_1_280 ec65329_4298_1_335

@[reducible] noncomputable def _root_.ec65329_4298_1_355 :
    Nat :=
  Nat.add ec65329_4298_1_329 ec65329_4298_1_319

@[reducible] noncomputable def _root_.ec65329_4298_1_356 :
    Nat :=
  Nat.add ec65329_4298_1_344 ec65329_4298_1_300

@[reducible] noncomputable def _root_.ec65329_4298_1_357 :
    Nat :=
  Nat.add ec65329_4298_1_294 ec65329_4298_1_347

@[reducible] noncomputable def _root_.ec65329_4298_1_358 :
    Nat :=
  Nat.add ec65329_4298_1_330 ec65329_4298_1_333

@[reducible] noncomputable def _root_.ec65329_4298_1_359 :
    Nat :=
  Nat.add ec65329_4298_1_325 ec65329_4298_1_343

@[reducible] noncomputable def _root_.ec65329_4298_1_360 :
    Nat :=
  Nat.add ec65329_4298_1_332 ec65329_4298_1_337

@[reducible] noncomputable def _root_.ec65329_4298_1_361 :
    Nat :=
  Nat.add ec65329_4298_1_327 ec65329_4298_1_346

@[reducible] noncomputable def _root_.ec65329_4298_1_362 :
    Nat :=
  Nat.add ec65329_4298_1_351 ec65329_4298_1_339

@[reducible] noncomputable def _root_.ec65329_4298_1_363 :
    Nat :=
  Nat.add ec65329_4298_1_348 ec65329_4298_1_350

@[reducible] noncomputable def _root_.ec65329_4298_1_364 :
    Nat :=
  Nat.add ec65329_4298_1_340 ec65329_4298_1_355

@[reducible] noncomputable def _root_.ec65329_4298_1_365 :
    Nat :=
  Nat.add ec65329_4298_1_349 ec65329_4298_1_353

@[reducible] noncomputable def _root_.ec65329_4298_1_366 :
    Nat :=
  Nat.add ec65329_4298_1_323 ec65329_4298_1_359

@[reducible] noncomputable def _root_.ec65329_4298_1_367 :
    Nat :=
  Nat.add ec65329_4298_1_354 ec65329_4298_1_357

@[reducible] noncomputable def _root_.ec65329_4298_1_368 :
    Nat :=
  Nat.add ec65329_4298_1_352 ec65329_4298_1_360

@[reducible] noncomputable def _root_.ec65329_4298_1_369 :
    Nat :=
  Nat.add ec65329_4298_1_356 ec65329_4298_1_364

@[reducible] noncomputable def _root_.ec65329_4298_1_370 :
    Nat :=
  Nat.add ec65329_4298_1_358 ec65329_4298_1_365

@[reducible] noncomputable def _root_.ec65329_4298_1_371 :
    Nat :=
  Nat.add ec65329_4298_1_361 ec65329_4298_1_366

@[reducible] noncomputable def _root_.ec65329_4298_1_372 :
    Nat :=
  Nat.add ec65329_4298_1_362 ec65329_4298_1_367

@[reducible] noncomputable def _root_.ec65329_4298_1_373 :
    Nat :=
  Nat.add ec65329_4298_1_363 ec65329_4298_1_371

@[reducible] noncomputable def _root_.ec65329_4298_1_374 :
    Nat :=
  Nat.add ec65329_4298_1_368 ec65329_4298_1_369

@[reducible] noncomputable def _root_.ec65329_4298_1_375 :
    Nat :=
  Nat.add ec65329_4298_1_370 ec65329_4298_1_372

@[reducible] noncomputable def _root_.ec65329_4298_1_376 :
    Nat :=
  Nat.add ec65329_4298_1_373 ec65329_4298_1_374

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end


