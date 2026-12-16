-- Prove2me | Definitions.hex_26.hex_e5.Def_OAIQ842AE004
-- name    : OAIQ842AE004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T01:18:39.599626+00:00
-- url     : https://prove2.me/theorems/26e52bee-f35a-593e-bbb0-f11f1f582672
-- title:
--   Definitions bundle OAIQ842AE004 of the split of OpenAI, The abc conjecture
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3337 declarations of OpenAI's Lean: 3080 definitions, 10 inductive types or structures, 14 instances and 233 theorems. The definitions and types are `OAI.NumberTheory.ABC.Cost.StackBound.carrierLayout`, `OAI.NumberTheory.ABC.Cost.StackBound.transport`, `OAI.NumberTheory.ABC.Cost.UpperPrice.quad`, `OAI.NumberTheory.ABC.Cost.adjust`, `OAI.NumberTheory.ABC.Cost.labelCost`, `OAI.NumberTheory.ABC.Cost.stack`, `OAI.NumberTheory.ABC.Cost.thresh`, `OAI.NumberTheory.ABC.Cost.vertical`, `OAI.NumberTheory.ABC.Decoder.NormalForm.liftZ`, `OAI.NumberTheory.ABC.Decoder.NormalForm.point`, `OAI.NumberTheory.ABC.Decoder.NormalForm.translate`, `OAI.NumberTheory.ABC.Decoder.Orbit.Interpolates`, `OAI.NumberTheory.ABC.Decoder.Reads`, `OAI.NumberTheory.ABC.Decoder.centers`, `OAI.NumberTheory.ABC.Decoder.combine`, `OAI.NumberTheory.ABC.Effective.Assembly.data`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_100`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_101`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_102`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_103`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_104`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_105`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_107`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_111`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_112`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_113`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_114`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_115`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_116`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_117`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_118`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_121`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_122`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_123`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_127`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_128`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_129`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_13`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_130`, `OAI.NumberTheory.ABC.Effective.Assembly.ec87256_2519_1_132` and 3050 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_StackBoundApply`, `ABC_Cost_StackBoundProof`, `ABC_Cost_TailRectangle`, `ABC_Cost_TailResult`, `ABC_Decoder_OrbitProof`, `ABC_Decoder_PacketLine`, `ABC_Decoder_Robust`, `ABC_Decoder_Transfer`, `ABC_Effective_Assembly`, `ABC_Effective_Fold_BoxScales`, `ABC_Effective_Fold_CongruenceBridge`, `LogValuation_Basic`, `LogValuation_Extension`, `LogValuation_Gauss`, `LogValuation_Trivial`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_Tropical_Trajectory`, `Transcendence_Tensor_WireGeometry_Crossing`.
--
--   **Imports.** It imports the bundles `OAIQ842AE000`, `OAIQ842AE001` and `OAIQ842AE002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ842AE009` and `OAIQ842AE019`; the statements `OAI_NumberTheory_ABC_Effective_Assembly_network`, `OAI.NumberTheory.ABC.Effective.Assembly.network_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_3744_1_1139` and `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842`; the proofs of `OAI_NumberTheory_ABC_Cost_boundSpec`, `OAI.NumberTheory.ABC.Cost.boundSpec_q842`, `OAI_NumberTheory_ABC_Cost_price_jump`, `OAI.NumberTheory.ABC.Cost.price_jump_q842`, `OAI_NumberTheory_ABC_Decoder_decoder`, `OAI.NumberTheory.ABC.Decoder.decoder_q842`, `OAI_NumberTheory_ABC_Effective_Assembly_criterion_of_transport`, `OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842`, `OAI_NumberTheory_ABC_Effective_Assembly_network`, `OAI.NumberTheory.ABC.Effective.Assembly.network_q842`, `OAI_NumberTheory_ABC_Effective_Fold_ec83087_3744_1_1139` and `OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842`.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Monoid.ToMulBot
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Definitions.hex_f1.hex_24.Def_OAIQ842AE001
import Definitions.hex_ec.hex_19.Def_OAIQ842AE002

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Layout_Restrictions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-! ## Restriction calculus -/

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_StackBoundProof
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with "local" map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  (A L M T : Plane)

lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

abbrev carrierLayout {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

/-- Retrieve transport between A, T from carrier and auxiliary wires
sized to the mask fibres. -/
lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  -- Outer variables (x, y) live at A, T and compute their masks.
  -- Dummies (u, v) at L, M input to the carrier. On carrier
  -- support these have the claimed masks, and wire support
  -- makes their fibre indices match too, so (u, v) = (x, y).
  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [carrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, carrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_StackBoundApply
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.Cost.StackBound

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (Int.castRingHom K)

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_TailRectangle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rectangle estimate from two ranks

`UpperPrice.cheap_rectangle` is the variant of the rectangle estimate
of Section 10 needed in Section 12.1.

We place packet legs at the bottom corners of the unit-width rectangle
and transport legs at the top corners. This placement is the midpoint of
a horizontal two-point placement and a vertical two-point placement.
Thus we can pay with a combination of two flattening ranks, with only
a constant overhead from the upper price midpoint rule.

We also incorporate the cost to move the packet legs out to A and T
(left and right, respectively).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

end OAI.NumberTheory.ABC.Cost.UpperPrice
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_TailResult
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

variable (σ : Scale)

/-- Threshold between few and many selected channels in StackRank. -/
def thresh := σ.beta * σ.n / 2

/-- Budget for the log number of labels. -/
def labelCost := 1001 * σ.n * σ.B

/-- Adjustment to horizontal log rank relative to full input dimension. -/
def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

/-- Vertical log-rank budget. -/
def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_OrbitProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial translates of the normal-form cell

We verify `OrbitStatement` using normal forms `N`. Functoriality allows us
to compute polynomial substitutions by specializing group operations.
Weights give the degree estimate as well as application to decoding
at the center (`center`). Two one-parameter arguments give the
other properties:

* `tri`: deform the translating element to the identity along a dilation.
  With the parameter included, we still have bounded Carnot degree.
* `line`: vary the translating element along an elementary line. Anchor it
  at a prescribed integer. Around any other integer the mismatch to a
  standard small step is hidden, so we shift it into the increment by
  conjugation.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder
namespace NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable (p : ℕ) {s : ℕ} [Fact p.Prime]

/-- View an integral matrix over the Witt ring. -/
def liftZ {R : Type*} [CommRing R] :
    G s ℤ →* G s (W p s R) :=
  Unitriangular.map (Int.castRingHom (W p s R))

/-! ## The translates -/

/-- Translate the generic cell point by an integral group element. -/
def translate (g : G s ℤ) : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
  N (liftZ p g * cell p X)

def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  coords (translate p g)

/-! ## Lines -/

end NormalForm

end OAI.NumberTheory.ABC.Decoder
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_PacketLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on an elementary line

The orbit data supply a polynomial path anchored at a chosen integer on the
line, with degree control in the Carnot grading and changes of increment
controlled for small weight. Extracting an increment coefficient thus gives
a polynomial section with Taylor coefficients landing in enlarged packets.
We finally lower its degree by a power of Frobenius. See Section 7.2.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)

variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)

def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)

end OAI.NumberTheory.ABC.Decoder.Orbit
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer polarized certificates to a product of orbits

The transfer operator `T` first polarizes (channels encoded by `A`),
then substitutes for each channel the central vector after undoing
the mask (`Orbit.center`). It is linear and preserves constants.
It carries jet vanishing at the input to the degree and order
bounds needed for `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar

variable {n p s q : ℕ} [Fact p.Prime]

local notation "Out" => MvPolynomial (Fin n × Slot s) (ZMod p)
local notation "WC" => W p s (MvPolynomial (Slot s) (ZMod p))

def combine (θ : Fin n → WC) (i : Fin n) : W p s Out :=
  W.map (rename (Prod.mk i)) (θ i)

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Robust
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust decoding (§6)

Apply the transfer operator to each entry of the certificate;
it is linear and preserves constants, so probe differences and
identity comparison satisfy the required residual conditions.
Combine `exists_transfer` and `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}

local notation "Out" => MvPolynomial (Fin n × Slot s) (ZMod p)

/-- Product with a probe is the target constant matrix up to residuals. -/
def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row Out) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))

def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Assembly
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

/-! ## Multiplicity parameters -/

@[reducible] noncomputable def ec87256_851_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_29 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec87256_851_1_30 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_851_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_15

@[reducible] noncomputable def ec87256_851_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_851_1_8

@[reducible] noncomputable def ec87256_851_1_38 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_12 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec87256_851_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec87256_851_1_25

@[reducible] noncomputable def ec87256_851_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) ec87256_851_1_4

@[reducible] noncomputable def ec87256_851_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) ec87256_851_1_14

@[reducible] noncomputable def ec87256_851_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) ec87256_851_1_22

@[reducible] noncomputable def ec87256_851_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_851_1_10

@[reducible] noncomputable def ec87256_851_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_9

@[reducible] noncomputable def ec87256_851_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec87256_851_1_20

@[reducible] noncomputable def ec87256_851_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) ec87256_851_1_6

@[reducible] noncomputable def ec87256_851_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_851_1_19

@[reducible] noncomputable def ec87256_851_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_24

@[reducible] noncomputable def ec87256_851_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec87256_851_1_15

@[reducible] noncomputable def ec87256_851_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_851_1_0

@[reducible] noncomputable def ec87256_851_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_851_1_21

@[reducible] noncomputable def ec87256_851_1_54 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_12 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec87256_851_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) ec87256_851_1_18

@[reducible] noncomputable def ec87256_851_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_851_1_2

@[reducible] noncomputable def ec87256_851_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) ec87256_851_1_5

@[reducible] noncomputable def ec87256_851_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_12 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec87256_851_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196608) (ec87256_851_1_30 p)

@[reducible] noncomputable def ec87256_851_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_851_1_32

@[reducible] noncomputable def ec87256_851_1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196608000) (ec87256_851_1_29 p)

@[reducible] noncomputable def ec87256_851_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec87256_851_1_31

@[reducible] noncomputable def ec87256_851_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_57

@[reducible] noncomputable def ec87256_851_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_851_1_32

@[reducible] noncomputable def ec87256_851_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_851_1_27

@[reducible] noncomputable def ec87256_851_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec87256_851_1_28

@[reducible] noncomputable def ec87256_851_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_57

@[reducible] noncomputable def ec87256_851_1_71 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) ec87256_851_1_49

@[reducible] noncomputable def ec87256_851_1_72 :
    Nat :=
  ec87256_851_1_70 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_34

@[reducible] noncomputable def ec87256_851_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec87256_851_1_39

@[reducible] noncomputable def ec87256_851_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_851_1_51

@[reducible] noncomputable def ec87256_851_1_76 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec87256_851_1_34

@[reducible] noncomputable def ec87256_851_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) ec87256_851_1_47

@[reducible] noncomputable def ec87256_851_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec87256_851_1_46

@[reducible] noncomputable def ec87256_851_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) ec87256_851_1_59

@[reducible] noncomputable def ec87256_851_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_851_1_48

@[reducible] noncomputable def ec87256_851_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) ec87256_851_1_42

@[reducible] noncomputable def ec87256_851_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_54 p)

@[reducible] noncomputable def ec87256_851_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) ec87256_851_1_41

@[reducible] noncomputable def ec87256_851_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_851_1_44

@[reducible] noncomputable def ec87256_851_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_851_1_37

@[reducible] noncomputable def ec87256_851_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_45

@[reducible] noncomputable def ec87256_851_1_87 :
    Nat :=
  ec87256_851_1_65 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) ec87256_851_1_40

@[reducible] noncomputable def ec87256_851_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_851_1_52

@[reducible] noncomputable def ec87256_851_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) ec87256_851_1_55

@[reducible] noncomputable def ec87256_851_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_60 p)

@[reducible] noncomputable def ec87256_851_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_49

@[reducible] noncomputable def ec87256_851_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_74

@[reducible] noncomputable def ec87256_851_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_75

@[reducible] noncomputable def ec87256_851_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_80

@[reducible] noncomputable def ec87256_851_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_78

@[reducible] noncomputable def ec87256_851_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_92

@[reducible] noncomputable def ec87256_851_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_73

@[reducible] noncomputable def ec87256_851_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_85

@[reducible] noncomputable def ec87256_851_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_89

@[reducible] noncomputable def ec87256_851_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_81

@[reducible] noncomputable def ec87256_851_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_75

@[reducible] noncomputable def ec87256_851_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_78

@[reducible] noncomputable def ec87256_851_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 206158431256577) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_79

@[reducible] noncomputable def ec87256_851_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_83

@[reducible] noncomputable def ec87256_851_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_88

@[reducible] noncomputable def ec87256_851_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_73

@[reducible] noncomputable def ec87256_851_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_89

@[reducible] noncomputable def ec87256_851_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_74

@[reducible] noncomputable def ec87256_851_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 449383424) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_88

@[reducible] noncomputable def ec87256_851_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_83

@[reducible] noncomputable def ec87256_851_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_79

@[reducible] noncomputable def ec87256_851_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_85

@[reducible] noncomputable def ec87256_851_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_90

@[reducible] noncomputable def ec87256_851_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_81

@[reducible] noncomputable def ec87256_851_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec87256_851_1_66

@[reducible] noncomputable def ec87256_851_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_92

@[reducible] noncomputable def ec87256_851_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_84

@[reducible] noncomputable def ec87256_851_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_90

@[reducible] noncomputable def ec87256_851_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_77

@[reducible] noncomputable def ec87256_851_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_77

@[reducible] noncomputable def ec87256_851_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_80

@[reducible] noncomputable def ec87256_851_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_84

@[reducible] noncomputable def ec87256_851_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_851_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_851_1_73

@[reducible] noncomputable def ec87256_851_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_86

@[reducible] noncomputable def ec87256_851_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec87256_851_1_135 :
    Nat :=
  ec87256_851_1_117 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_136 :
    Nat :=
  ec87256_851_1_131 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_137 :
    Nat :=
  ec87256_851_1_102 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_139 :
    Nat :=
  ec87256_851_1_125 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_140 :
    Nat :=
  ec87256_851_1_110 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_141 :
    Nat :=
  ec87256_851_1_104 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_142 :
    Nat :=
  ec87256_851_1_114 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_143 :
    Nat :=
  ec87256_851_1_115 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_144 :
    Nat :=
  ec87256_851_1_107 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_146 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec87256_851_1_82 p)

@[reducible] noncomputable def ec87256_851_1_147 :
    Nat :=
  ec87256_851_1_112 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_149 :
    Nat :=
  ec87256_851_1_98 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_151 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_851_1_87

@[reducible] noncomputable def ec87256_851_1_152 :
    Nat :=
  ec87256_851_1_65 ec87256_851_1_2

@[reducible] noncomputable def ec87256_851_1_154 :
    Nat :=
  ec87256_851_1_130 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec87256_851_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec87256_851_1_156 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec87256_851_1_72

@[reducible] noncomputable def ec87256_851_1_158 :
    Nat :=
  ec87256_851_1_109 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_159 :
    Nat :=
  ec87256_851_1_123 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_160 :
    Nat :=
  ec87256_851_1_100 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_162 :
    Nat :=
  ec87256_851_1_120 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_164 :
    Nat :=
  ec87256_851_1_129 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_165 :
    Nat :=
  ec87256_851_1_106 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_166 :
    Nat :=
  ec87256_851_1_127 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_167 :
    Nat :=
  ec87256_851_1_97 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_168 :
    Nat :=
  ec87256_851_1_94 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) ec87256_851_1_92 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1577058308) ec87256_851_1_92

@[reducible] noncomputable def ec87256_851_1_170 :
    Nat :=
  ec87256_851_1_96 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_171 :
    Nat :=
  ec87256_851_1_113 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_173 :
    Nat :=
  ec87256_851_1_103 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_174 :
    Nat :=
  ec87256_851_1_122 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_175 :
    Nat :=
  ec87256_851_1_126 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_177 :
    Nat :=
  ec87256_851_1_128 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_178 :
    Nat :=
  ec87256_851_1_118 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_179 :
    Nat :=
  ec87256_851_1_121 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_180 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128849018880000000) (ec87256_851_1_91 p)

@[reducible] noncomputable def ec87256_851_1_181 :
    Nat :=
  ec87256_851_1_99 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_851_1_133

@[reducible] noncomputable def ec87256_851_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_851_1_133

@[reducible] noncomputable def ec87256_851_1_184 :
    Nat :=
  ec87256_851_1_122 ec87256_851_1_18

@[reducible] noncomputable def ec87256_851_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec87256_851_1_186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec87256_851_1_187 :
    Nat :=
  Nat.mul (nat_lit 206158431256577) ec87256_851_1_147

@[reducible] noncomputable def ec87256_851_1_188 :
    Nat :=
  ec87256_851_1_112 ec87256_851_1_4

@[reducible] noncomputable def ec87256_851_1_189 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_851_1_144

@[reducible] noncomputable def ec87256_851_1_190 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_162

@[reducible] noncomputable def ec87256_851_1_191 :
    Nat :=
  ec87256_851_1_98 ec87256_851_1_20

@[reducible] noncomputable def ec87256_851_1_192 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_851_1_143

@[reducible] noncomputable def ec87256_851_1_193 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_181

@[reducible] noncomputable def ec87256_851_1_194 :
    Nat :=
  ec87256_851_1_97 ec87256_851_1_19

@[reducible] noncomputable def ec87256_851_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec87256_851_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec87256_851_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 876174119010308))

@[reducible] noncomputable def ec87256_851_1_198 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_851_1_160

@[reducible] noncomputable def ec87256_851_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec87256_851_1_200 :
    Nat :=
  ec87256_851_1_109 ec87256_851_1_5

@[reducible] noncomputable def ec87256_851_1_201 :
    Nat :=
  ec87256_851_1_121 ec87256_851_1_8

@[reducible] noncomputable def ec87256_851_1_202 :
    Nat :=
  ec87256_851_1_115 ec87256_851_1_25

@[reducible] noncomputable def ec87256_851_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 791412740))

@[reducible] noncomputable def ec87256_851_1_204 :
    Nat :=
  ec87256_851_1_118 ec87256_851_1_14

@[reducible] noncomputable def ec87256_851_1_205 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_164

@[reducible] noncomputable def ec87256_851_1_206 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_139

@[reducible] noncomputable def ec87256_851_1_207 :
    Nat :=
  ec87256_851_1_110 ec87256_851_1_14

@[reducible] noncomputable def ec87256_851_1_208 :
    Nat :=
  ec87256_851_1_99 ec87256_851_1_24

@[reducible] noncomputable def ec87256_851_1_209 :
    Nat :=
  ec87256_851_1_100 ec87256_851_1_15

@[reducible] noncomputable def ec87256_851_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472))

@[reducible] noncomputable def ec87256_851_1_211 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_140

@[reducible] noncomputable def ec87256_851_1_212 :
    Nat :=
  ec87256_851_1_123 ec87256_851_1_22

@[reducible] noncomputable def ec87256_851_1_213 :
    Nat :=
  ec87256_851_1_106 ec87256_851_1_0

@[reducible] noncomputable def ec87256_851_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5767172))

@[reducible] noncomputable def ec87256_851_1_215 :
    Nat :=
  ec87256_851_1_126 ec87256_851_1_10

@[reducible] noncomputable def ec87256_851_1_216 :
    Nat :=
  Nat.mul (nat_lit 449383424) ec87256_851_1_166

@[reducible] noncomputable def ec87256_851_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1577058308))

@[reducible] noncomputable def ec87256_851_1_218 :
    Nat :=
  ec87256_851_1_113 ec87256_851_1_15

@[reducible] noncomputable def ec87256_851_1_219 :
    Nat :=
  ec87256_851_1_117 ec87256_851_1_4

@[reducible] noncomputable def ec87256_851_1_220 :
    Nat :=
  ec87256_851_1_127 ec87256_851_1_18

@[reducible] noncomputable def ec87256_851_1_221 :
    Nat :=
  ec87256_851_1_107 ec87256_851_1_20

@[reducible] noncomputable def ec87256_851_1_222 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_851_1_136

@[reducible] noncomputable def ec87256_851_1_223 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_851_1_171

@[reducible] noncomputable def ec87256_851_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec87256_851_1_225 :
    Nat :=
  ec87256_851_1_183 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_226 :
    Nat :=
  ec87256_851_1_102 ec87256_851_1_8

@[reducible] noncomputable def ec87256_851_1_227 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_851_1_170

@[reducible] noncomputable def ec87256_851_1_228 :
    Nat :=
  ec87256_851_1_128 ec87256_851_1_6

@[reducible] noncomputable def ec87256_851_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec87256_851_1_230 :
    Nat :=
  ec87256_851_1_103 ec87256_851_1_21

@[reducible] noncomputable def ec87256_851_1_231 :
    Nat :=
  ec87256_851_1_120 ec87256_851_1_5

@[reducible] noncomputable def ec87256_851_1_232 :
    Nat :=
  ec87256_851_1_96 ec87256_851_1_0

@[reducible] noncomputable def ec87256_851_1_233 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec87256_851_1_141

@[reducible] noncomputable def ec87256_851_1_234 :
    Nat :=
  Nat.mul (nat_lit 439875) ec87256_851_1_149

@[reducible] noncomputable def ec87256_851_1_235 :
    Nat :=
  ec87256_851_1_131 ec87256_851_1_10

@[reducible] noncomputable def ec87256_851_1_236 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_851_1_142

@[reducible] noncomputable def ec87256_851_1_237 :
    Nat :=
  ec87256_851_1_114 ec87256_851_1_21

@[reducible] noncomputable def ec87256_851_1_238 :
    Nat :=
  ec87256_851_1_94 ec87256_851_1_25

@[reducible] noncomputable def ec87256_851_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5242884))

@[reducible] noncomputable def ec87256_851_1_240 :
    Nat :=
  Nat.mul (nat_lit 206158431256577) ec87256_851_1_174

@[reducible] noncomputable def ec87256_851_1_241 :
    Nat :=
  Nat.mul (nat_lit 2) ec87256_851_1_179

@[reducible] noncomputable def ec87256_851_1_242 :
    Nat :=
  ec87256_851_1_129 ec87256_851_1_6

@[reducible] noncomputable def ec87256_851_1_243 :
    Nat :=
  ec87256_851_1_104 ec87256_851_1_22

@[reducible] noncomputable def ec87256_851_1_244 :
    Nat :=
  ec87256_851_1_182 (nat_lit 1)

@[reducible] noncomputable def ec87256_851_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231610454164132331520000000))

@[reducible] noncomputable def ec87256_851_1_246 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_851_1_162

@[reducible] noncomputable def ec87256_851_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) (nat_lit 1) ec87256_851_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516272248852578308))

@[reducible] noncomputable def ec87256_851_1_248 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_851_1_174

@[reducible] noncomputable def ec87256_851_1_249 :
    Nat :=
  ec87256_851_1_130 ec87256_851_1_19

@[reducible] noncomputable def ec87256_851_1_250 :
    Nat :=
  ec87256_851_1_125 ec87256_851_1_24

@[reducible] noncomputable def ec87256_851_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec87256_851_1_151

@[reducible] noncomputable def ec87256_851_1_254 :
    Nat :=
  ec87256_851_1_103 ec87256_851_1_52

@[reducible] noncomputable def ec87256_851_1_255 :
    Nat :=
  ec87256_851_1_125 ec87256_851_1_49

@[reducible] noncomputable def ec87256_851_1_256 :
    Nat :=
  Nat.mul (nat_lit 196608000) ec87256_851_1_208

@[reducible] noncomputable def ec87256_851_1_257 :
    Nat :=
  ec87256_851_1_130 ec87256_851_1_48

@[reducible] noncomputable def ec87256_851_1_258 :
    Nat :=
  ec87256_851_1_123 ec87256_851_1_42

@[reducible] noncomputable def ec87256_851_1_259 :
    Nat :=
  ec87256_851_1_97 ec87256_851_1_48

@[reducible] noncomputable def ec87256_851_1_260 :
    Nat :=
  ec87256_851_1_183 ec87256_851_1_9

@[reducible] noncomputable def ec87256_851_1_261 :
    Nat :=
  Nat.mul (nat_lit 64) ec87256_851_1_221

@[reducible] noncomputable def ec87256_851_1_262 :
    Nat :=
  Nat.mul (nat_lit 20493) ec87256_851_1_249

@[reducible] noncomputable def ec87256_851_1_263 :
    Nat :=
  ec87256_851_1_114 ec87256_851_1_52

@[reducible] noncomputable def ec87256_851_1_264 :
    Nat :=
  ec87256_851_1_104 ec87256_851_1_42

@[reducible] noncomputable def ec87256_851_1_265 :
    Nat :=
  ec87256_851_1_100 ec87256_851_1_34

@[reducible] noncomputable def ec87256_851_1_266 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_851_1_213

@[reducible] noncomputable def ec87256_851_1_267 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_851_1_200

@[reducible] noncomputable def ec87256_851_1_268 :
    Nat :=
  ec87256_851_1_110 ec87256_851_1_41

@[reducible] noncomputable def ec87256_851_1_269 :
    Nat :=
  ec87256_851_1_109 ec87256_851_1_59

@[reducible] noncomputable def ec87256_851_1_270 :
    Nat :=
  ec87256_851_1_96 ec87256_851_1_51

@[reducible] noncomputable def ec87256_851_1_271 :
    Nat :=
  ec87256_851_1_107 ec87256_851_1_46

@[reducible] noncomputable def ec87256_851_1_272 :
    Nat :=
  ec87256_851_1_118 ec87256_851_1_41

@[reducible] noncomputable def ec87256_851_1_273 :
    Nat :=
  Nat.mul (nat_lit 1280) ec87256_851_1_244

@[reducible] noncomputable def ec87256_851_1_274 :
    Nat :=
  ec87256_851_1_126 ec87256_851_1_44

@[reducible] noncomputable def ec87256_851_1_275 :
    Nat :=
  ec87256_851_1_117 ec87256_851_1_40

@[reducible] noncomputable def ec87256_851_1_276 :
    Nat :=
  ec87256_851_1_129 ec87256_851_1_47

@[reducible] noncomputable def ec87256_851_1_277 :
    Nat :=
  ec87256_851_1_122 ec87256_851_1_55

@[reducible] noncomputable def ec87256_851_1_278 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_851_1_230

@[reducible] noncomputable def ec87256_851_1_279 :
    Nat :=
  ec87256_851_1_128 ec87256_851_1_47

@[reducible] noncomputable def ec87256_851_1_280 :
    Nat :=
  ec87256_851_1_120 ec87256_851_1_59

@[reducible] noncomputable def ec87256_851_1_281 :
    Nat :=
  ec87256_851_1_115 ec87256_851_1_39

@[reducible] noncomputable def ec87256_851_1_282 :
    Nat :=
  ec87256_851_1_113 ec87256_851_1_34

@[reducible] noncomputable def ec87256_851_1_283 :
    Nat :=
  ec87256_851_1_112 ec87256_851_1_40

@[reducible] noncomputable def ec87256_851_1_284 :
    Nat :=
  ec87256_851_1_131 ec87256_851_1_44

@[reducible] noncomputable def ec87256_851_1_285 :
    Nat :=
  ec87256_851_1_182 ec87256_851_1_9

@[reducible] noncomputable def ec87256_851_1_286 :
    Nat :=
  ec87256_851_1_94 ec87256_851_1_39

@[reducible] noncomputable def ec87256_851_1_287 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_851_1_191

@[reducible] noncomputable def ec87256_851_1_288 :
    Nat :=
  ec87256_851_1_106 ec87256_851_1_51

@[reducible] noncomputable def ec87256_851_1_289 :
    Nat :=
  ec87256_851_1_127 ec87256_851_1_55

@[reducible] noncomputable def ec87256_851_1_290 :
    Nat :=
  Nat.mul (nat_lit 12884901888000) ec87256_851_1_219

@[reducible] noncomputable def ec87256_851_1_291 :
    Nat :=
  ec87256_851_1_102 ec87256_851_1_37

@[reducible] noncomputable def ec87256_851_1_292 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_851_1_238

@[reducible] noncomputable def ec87256_851_1_293 :
    Nat :=
  ec87256_851_1_99 ec87256_851_1_49

@[reducible] noncomputable def ec87256_851_1_294 :
    Nat :=
  Nat.mul (nat_lit 196608) ec87256_851_1_204

@[reducible] noncomputable def ec87256_851_1_295 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_851_1_228

@[reducible] noncomputable def ec87256_851_1_296 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_851_1_209

@[reducible] noncomputable def ec87256_851_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 57902613283128886688743422)) ec87256_851_1_248

@[reducible] noncomputable def ec87256_851_1_298 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_851_1_282

@[reducible] noncomputable def ec87256_851_1_299 :
    Nat :=
  Nat.mul (nat_lit 196608000) ec87256_851_1_269

@[reducible] noncomputable def ec87256_851_1_300 :
    Nat :=
  Nat.mul (nat_lit 196608000) ec87256_851_1_293

@[reducible] noncomputable def ec87256_851_1_301 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_851_1_257

@[reducible] noncomputable def ec87256_851_1_302 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_851_1_279

@[reducible] noncomputable def ec87256_851_1_303 :
    Nat :=
  Nat.mul (nat_lit 1000) ec87256_851_1_272

@[reducible] noncomputable def ec87256_851_1_304 :
    Nat :=
  Nat.mul (nat_lit 594) ec87256_851_1_263

@[reducible] noncomputable def ec87256_851_1_305 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_851_1_274

@[reducible] noncomputable def ec87256_851_1_306 :
    Nat :=
  Nat.mul (nat_lit 20493) ec87256_851_1_260

@[reducible] noncomputable def ec87256_851_1_307 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87256_851_1_275

@[reducible] noncomputable def ec87256_851_1_308 :
    Nat :=
  Nat.mul (nat_lit 196608) ec87256_851_1_258

@[reducible] noncomputable def ec87256_851_1_309 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_851_1_254

@[reducible] noncomputable def ec87256_851_1_310 :
    Nat :=
  Nat.mul (nat_lit 128849018880000000) ec87256_851_1_289

@[reducible] noncomputable def ec87256_851_1_311 :
    Nat :=
  ec87256_851_1_183 ec87256_851_1_45

@[reducible] noncomputable def ec87256_851_1_312 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_851_1_260

@[reducible] noncomputable def ec87256_851_1_313 :
    Nat :=
  Nat.mul (nat_lit 300) ec87256_851_1_284

@[reducible] noncomputable def ec87256_851_1_314 :
    Nat :=
  ec87256_851_1_182 ec87256_851_1_45

@[reducible] noncomputable def ec87256_851_1_315 :
    Nat :=
  Nat.mul (nat_lit 12800) ec87256_851_1_259

@[reducible] noncomputable def ec87256_851_1_316 :
    Nat :=
  ec87256_851_1_183 ec87256_851_1_86

@[reducible] noncomputable def ec87256_851_1_317 :
    Nat :=
  ec87256_851_1_182 ec87256_851_1_86

@[reducible] noncomputable def ec87256_851_1_320 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_851_1_317

@[reducible] noncomputable def ec87256_851_1_321 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_851_1_316

@[reducible] noncomputable def ec87256_851_1_322 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_251 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_851_1_36

@[reducible] noncomputable def ec87256_851_1_323 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_251 (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_851_1_58

@[reducible] noncomputable def ec87256_851_1_324 :
    Nat :=
  Nat.add ec87256_851_1_156 ec87256_851_1_152

@[reducible] noncomputable def ec87256_851_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_851_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec87256_851_1_19 ec87256_851_1_66 ec87256_851_1_155

@[reducible] noncomputable def ec87256_851_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_851_1_9 ec87256_851_1_66 ec87256_851_1_134

@[reducible] noncomputable def ec87256_851_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_851_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec87256_851_1_21 ec87256_851_1_28 ec87256_851_1_224

@[reducible] noncomputable def ec87256_851_1_328 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_322 p)

@[reducible] noncomputable def ec87256_851_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_851_1_319

@[reducible] noncomputable def ec87256_851_1_330 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_323 p)

@[reducible] noncomputable def ec87256_851_1_331 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_251 (ec87256_851_1_54 p) ec87256_851_1_56

@[reducible] noncomputable def ec87256_851_1_332 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_251 (ec87256_851_1_60 p) ec87256_851_1_35

@[reducible] noncomputable def ec87256_851_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_851_1_332 p)

@[reducible] noncomputable def ec87256_851_1_334 :
    Nat :=
  Nat.add ec87256_851_1_226 ec87256_851_1_241

@[reducible] noncomputable def ec87256_851_1_335 :
    Nat :=
  Nat.add ec87256_851_1_291 ec87256_851_1_137

@[reducible] noncomputable def ec87256_851_1_336 :
    Nat :=
  Nat.add ec87256_851_1_286 ec87256_851_1_143

@[reducible] noncomputable def ec87256_851_1_337 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_851_1_331 p)

@[reducible] noncomputable def ec87256_851_1_338 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_15) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_50 (ec87256_851_1_82 p) ec87256_851_1_196

@[reducible] noncomputable def ec87256_851_1_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_851_1_329

@[reducible] noncomputable def ec87256_851_1_340 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_851_1_330 p)

@[reducible] noncomputable def ec87256_851_1_341 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196608) (ec87256_851_1_328 p)

@[reducible] noncomputable def ec87256_851_1_342 :
    Nat :=
  Nat.add ec87256_851_1_216 ec87256_851_1_184

@[reducible] noncomputable def ec87256_851_1_345 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196608000) (ec87256_851_1_332 p)

@[reducible] noncomputable def ec87256_851_1_346 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_332 p)

@[reducible] noncomputable def ec87256_851_1_347 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_331 p)

@[reducible] noncomputable def ec87256_851_1_348 :
    Nat :=
  Nat.add ec87256_851_1_280 ec87256_851_1_246

@[reducible] noncomputable def ec87256_851_1_349 :
    Nat :=
  Nat.add ec87256_851_1_295 ec87256_851_1_205

@[reducible] noncomputable def ec87256_851_1_350 :
    Nat :=
  Nat.add ec87256_851_1_256 ec87256_851_1_206

@[reducible] noncomputable def ec87256_851_1_351 :
    Nat :=
  Nat.add ec87256_851_1_290 ec87256_851_1_187

@[reducible] noncomputable def ec87256_851_1_352 :
    Nat :=
  Nat.add ec87256_851_1_212 ec87256_851_1_264

@[reducible] noncomputable def ec87256_851_1_353 :
    Nat :=
  Nat.add ec87256_851_1_271 ec87256_851_1_189

@[reducible] noncomputable def ec87256_851_1_354 :
    Nat :=
  Nat.add ec87256_851_1_234 ec87256_851_1_261

@[reducible] noncomputable def ec87256_851_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_337 p)

@[reducible] noncomputable def ec87256_851_1_356 :
    Nat :=
  Nat.add ec87256_851_1_281 ec87256_851_1_192

@[reducible] noncomputable def ec87256_851_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_851_1_333 p)

@[reducible] noncomputable def ec87256_851_1_358 :
    Nat :=
  Nat.add ec87256_851_1_301 ec87256_851_1_167

@[reducible] noncomputable def ec87256_851_1_359 :
    Nat :=
  Nat.add ec87256_851_1_220 ec87256_851_1_277

@[reducible] noncomputable def ec87256_851_1_360 :
    Nat :=
  Nat.add ec87256_851_1_227 ec87256_851_1_266

@[reducible] noncomputable def ec87256_851_1_361 :
    Nat :=
  Nat.add ec87256_851_1_265 ec87256_851_1_218

@[reducible] noncomputable def ec87256_851_1_362 :
    Nat :=
  Nat.add ec87256_851_1_293 ec87256_851_1_250

@[reducible] noncomputable def ec87256_851_1_363 :
    Nat :=
  Nat.add ec87256_851_1_232 ec87256_851_1_288

@[reducible] noncomputable def ec87256_851_1_364 :
    Nat :=
  Nat.add ec87256_851_1_294 ec87256_851_1_211

@[reducible] noncomputable def ec87256_851_1_365 :
    Nat :=
  Nat.add ec87256_851_1_208 ec87256_851_1_255

@[reducible] noncomputable def ec87256_851_1_366 :
    Nat :=
  ec87256_851_1_17 ec87256_851_1_342

@[reducible] noncomputable def ec87256_851_1_367 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec87256_851_1_347 p)

@[reducible] noncomputable def ec87256_851_1_368 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12884901888000) (ec87256_851_1_346 p)

@[reducible] noncomputable def ec87256_851_1_369 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196608000) (ec87256_851_1_357 p)

@[reducible] noncomputable def ec87256_851_1_370 :
    Nat :=
  Nat.add ec87256_851_1_236 ec87256_851_1_309

@[reducible] noncomputable def ec87256_851_1_371 :
    Nat :=
  Nat.add ec87256_851_1_310 ec87256_851_1_240

@[reducible] noncomputable def ec87256_851_1_372 :
    Nat :=
  Nat.add ec87256_851_1_198 ec87256_851_1_298

@[reducible] noncomputable def ec87256_851_1_373 :
    Nat :=
  Nat.add ec87256_851_1_300 ec87256_851_1_206

@[reducible] noncomputable def ec87256_851_1_374 :
    Nat :=
  Nat.add ec87256_851_1_307 ec87256_851_1_188

@[reducible] noncomputable def ec87256_851_1_375 :
    Nat :=
  Nat.add ec87256_851_1_308 ec87256_851_1_233

@[reducible] noncomputable def ec87256_851_1_376 :
    Nat :=
  Nat.add ec87256_851_1_222 ec87256_851_1_305

@[reducible] noncomputable def ec87256_851_1_377 :
    Nat :=
  Nat.add ec87256_851_1_313 ec87256_851_1_215

@[reducible] noncomputable def ec87256_851_1_378 :
    Nat :=
  Nat.add ec87256_851_1_302 ec87256_851_1_242

@[reducible] noncomputable def ec87256_851_1_379 :
    Nat :=
  Nat.add ec87256_851_1_299 ec87256_851_1_190

@[reducible] noncomputable def ec87256_851_1_380 :
    Nat :=
  Nat.add ec87256_851_1_303 ec87256_851_1_207

@[reducible] noncomputable def ec87256_851_1_381 :
    Nat :=
  ec87256_851_1_11 ec87256_851_1_358

@[reducible] noncomputable def ec87256_851_1_382 :
    Nat :=
  ec87256_851_1_7 ec87256_851_1_363

@[reducible] noncomputable def ec87256_851_1_383 :
    Nat :=
  ec87256_851_1_3 ec87256_851_1_354

@[reducible] noncomputable def ec87256_851_1_384 :
    Nat :=
  ec87256_851_1_1 ec87256_851_1_365

@[reducible] noncomputable def ec87256_851_1_385 :
    Nat :=
  ec87256_851_1_17 ec87256_851_1_359

@[reducible] noncomputable def ec87256_851_1_386 :
    Nat :=
  ec87256_851_1_16 ec87256_851_1_352

@[reducible] noncomputable def ec87256_851_1_387 :
    Nat :=
  ec87256_851_1_1 ec87256_851_1_362

@[reducible] noncomputable def ec87256_851_1_388 :
    Nat :=
  ec87256_851_1_23 ec87256_851_1_361

@[reducible] noncomputable def ec87256_851_1_389 :
    Nat :=
  Nat.add ec87256_851_1_262 ec87256_851_1_315

@[reducible] noncomputable def ec87256_851_1_390 :
    Nat :=
  Nat.add ec87256_851_1_306 ec87256_851_1_273

@[reducible] noncomputable def ec87256_851_1_391 :
    Nat :=
  Nat.add ec87256_851_1_304 ec87256_851_1_278

@[reducible] noncomputable def ec87256_851_1_393 :
    Nat :=
  ec87256_851_1_23 ec87256_851_1_377

@[reducible] noncomputable def ec87256_851_1_394 :
    Nat :=
  ec87256_851_1_3 ec87256_851_1_378

@[reducible] noncomputable def ec87256_851_1_395 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec87256_851_1_376

@[reducible] noncomputable def ec87256_851_1_396 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12884901887999)) ec87256_851_1_374

@[reducible] noncomputable def ec87256_851_1_397 :
    Nat :=
  ec87256_851_1_16 ec87256_851_1_380

@[reducible] noncomputable def ec87256_851_1_398 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec87256_851_1_370

@[reducible] noncomputable def ec87256_851_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_851_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec87256_851_1_48 ec87256_851_1_28 ec87256_851_1_325

@[reducible] noncomputable def ec87256_851_1_400 :
    Nat :=
  Nat.add ec87256_851_1_321 ec87256_851_1_225

@[reducible] noncomputable def ec87256_851_1_401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_851_1_45 ec87256_851_1_27 ec87256_851_1_326

@[reducible] noncomputable def ec87256_851_1_402 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec87256_851_1_389

@[reducible] noncomputable def ec87256_851_1_403 :
    Nat :=
  ec87256_851_1_7 ec87256_851_1_391

@[reducible] noncomputable def ec87256_851_1_404 :
    Nat :=
  ec87256_851_1_7 ec87256_851_1_390

@[reducible] noncomputable def ec87256_851_1_405 :
    Nat :=
  Nat.add ec87256_851_1_335 ec87256_851_1_201

@[reducible] noncomputable def ec87256_851_1_406 :
    Nat :=
  Nat.add ec87256_851_1_312 ec87256_851_1_320

@[reducible] noncomputable def ec87256_851_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_851_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec87256_851_1_8 ec87256_851_1_319 ec87256_851_1_185

@[reducible] noncomputable def ec87256_851_1_409 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) ec87256_851_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) ec87256_851_1_6 (ec87256_851_1_330 p) ec87256_851_1_239

@[reducible] noncomputable def ec87256_851_1_410 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) ec87256_851_1_22) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) ec87256_851_1_22 (ec87256_851_1_328 p) ec87256_851_1_214

@[reducible] noncomputable def ec87256_851_1_411 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec87256_851_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec87256_851_1_25 (ec87256_851_1_330 p) ec87256_851_1_199

@[reducible] noncomputable def ec87256_851_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_851_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec87256_851_1_0 ec87256_851_1_329 ec87256_851_1_229

@[reducible] noncomputable def ec87256_851_1_413 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) ec87256_851_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) ec87256_851_1_14 (ec87256_851_1_328 p) ec87256_851_1_203

@[reducible] noncomputable def ec87256_851_1_414 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_851_1_408

@[reducible] noncomputable def ec87256_851_1_415 :
    Nat :=
  ec87256_851_1_11 ec87256_851_1_406

@[reducible] noncomputable def ec87256_851_1_416 :
    Nat :=
  Nat.add ec87256_851_1_287 ec87256_851_1_353

@[reducible] noncomputable def ec87256_851_1_417 :
    Nat :=
  Nat.add ec87256_851_1_292 ec87256_851_1_356

@[reducible] noncomputable def ec87256_851_1_418 :
    Nat :=
  Nat.add ec87256_851_1_267 ec87256_851_1_348

@[reducible] noncomputable def ec87256_851_1_419 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_851_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec87256_851_1_10 (ec87256_851_1_347 p) ec87256_851_1_186

@[reducible] noncomputable def ec87256_851_1_421 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) ec87256_851_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) ec87256_851_1_5 (ec87256_851_1_346 p) ec87256_851_1_197

@[reducible] noncomputable def ec87256_851_1_422 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec87256_851_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec87256_851_1_20 (ec87256_851_1_347 p) ec87256_851_1_210

@[reducible] noncomputable def ec87256_851_1_423 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) ec87256_851_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) ec87256_851_1_4 (ec87256_851_1_346 p) ec87256_851_1_247

@[reducible] noncomputable def ec87256_851_1_424 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_851_1_414

@[reducible] noncomputable def ec87256_851_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_851_1_80 ec87256_851_1_399

@[reducible] noncomputable def ec87256_851_1_429 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) ec87256_851_1_18) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) ec87256_851_1_18 (ec87256_851_1_355 p) ec87256_851_1_245

@[reducible] noncomputable def ec87256_851_1_431 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1577058308) ec87256_851_1_24 (ec87256_851_1_357 p) ec87256_851_1_217

@[reducible] noncomputable def ec87256_851_1_434 :
    Nat :=
  ec87256_851_1_1 ec87256_851_1_418

@[reducible] noncomputable def ec87256_851_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec87256_851_1_416

@[reducible] noncomputable def ec87256_851_1_436 :
    Nat :=
  Nat.add ec87256_851_1_297 ec87256_851_1_385

@[reducible] noncomputable def ec87256_851_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_851_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_851_1_86 ec87256_851_1_32 ec87256_851_1_401

@[reducible] noncomputable def ec87256_851_1_438 :
    Nat :=
  Nat.add ec87256_851_1_400 ec87256_851_1_314

@[reducible] noncomputable def ec87256_851_1_439 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_851_1_37) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec87256_851_1_37 (ec87256_851_1_38 p) ec87256_851_1_407

@[reducible] noncomputable def ec87256_851_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_851_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec87256_851_1_51 ec87256_851_1_32 ec87256_851_1_412

@[reducible] noncomputable def ec87256_851_1_441 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5242884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5242884) ec87256_851_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5242884) ec87256_851_1_47 (ec87256_851_1_30 p) (ec87256_851_1_409 p)

@[reducible] noncomputable def ec87256_851_1_442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_851_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec87256_851_1_52 ec87256_851_1_329 ec87256_851_1_327

@[reducible] noncomputable def ec87256_851_1_443 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 791412740) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 791412740) ec87256_851_1_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 791412740) ec87256_851_1_41 (ec87256_851_1_29 p) (ec87256_851_1_413 p)

@[reducible] noncomputable def ec87256_851_1_444 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5767172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5767172) ec87256_851_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5767172) ec87256_851_1_42 (ec87256_851_1_30 p) (ec87256_851_1_410 p)

@[reducible] noncomputable def ec87256_851_1_445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec87256_851_1_438

@[reducible] noncomputable def ec87256_851_1_446 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_71 (ec87256_851_1_29 p) (ec87256_851_1_431 p)

@[reducible] noncomputable def ec87256_851_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_851_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec87256_851_1_2 ec87256_851_1_408 ec87256_851_1_195

@[reducible] noncomputable def ec87256_851_1_448 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516272248852578308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516272248852578308) ec87256_851_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516272248852578308) ec87256_851_1_40 (ec87256_851_1_91 p) (ec87256_851_1_423 p)

@[reducible] noncomputable def ec87256_851_1_449 :
    Nat :=
  Nat.add ec87256_851_1_371 ec87256_851_1_366

@[reducible] noncomputable def ec87256_851_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_15) :=
  ec87256_851_1_50 ec87256_851_1_414 ec87256_851_1_196

@[reducible] noncomputable def ec87256_851_1_451 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_851_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec87256_851_1_44 (ec87256_851_1_82 p) (ec87256_851_1_419 p)

@[reducible] noncomputable def ec87256_851_1_455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_851_1_133 ec87256_851_1_437

@[reducible] noncomputable def ec87256_851_1_457 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231610454164132331520000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231610454164132331520000000) ec87256_851_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231610454164132331520000000) ec87256_851_1_55 (ec87256_851_1_91 p) (ec87256_851_1_429 p)

@[reducible] noncomputable def ec87256_851_1_463 :
    Nat :=
  Nat.add ec87256_851_1_372 ec87256_851_1_388

@[reducible] noncomputable def ec87256_851_1_466 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_851_1_85 (ec87256_851_1_439 p)

@[reducible] noncomputable def ec87256_851_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_851_1_89 ec87256_851_1_442

@[reducible] noncomputable def ec87256_851_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_851_1_75 ec87256_851_1_440

@[reducible] noncomputable def ec87256_851_1_485 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 791412740) ec87256_851_1_83 (ec87256_851_1_443 p)

@[reducible] noncomputable def ec87256_851_1_486 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5242884) ec87256_851_1_77 (ec87256_851_1_441 p)

@[reducible] noncomputable def ec87256_851_1_489 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5767172) ec87256_851_1_81 (ec87256_851_1_444 p)

@[reducible] noncomputable def ec87256_851_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_851_1_57 ec87256_851_1_447

@[reducible] noncomputable def ec87256_851_1_512 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_169 (ec87256_851_1_446 p)

@[reducible] noncomputable def ec87256_851_1_518 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_851_1_84 (ec87256_851_1_451 p)

@[reducible] noncomputable def ec87256_851_1_522 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516272248852578308) ec87256_851_1_88 (ec87256_851_1_448 p)

@[reducible] noncomputable def ec87256_851_1_525 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec87256_851_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec87256_851_1_39 (ec87256_851_1_323 p) (ec87256_851_1_411 p)

@[reducible] noncomputable def ec87256_851_1_531 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231610454164132331520000000) ec87256_851_1_90 (ec87256_851_1_457 p)

@[reducible] noncomputable def ec87256_851_1_541 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_34) :=
  ec87256_851_1_76 ec87256_851_1_27 ec87256_851_1_450

@[reducible] noncomputable def ec87256_851_1_543 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_851_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_76 ec87256_851_1_414 (ec87256_851_1_338 p)

@[reducible] noncomputable def ec87256_851_1_544 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 876174119010308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 876174119010308) ec87256_851_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 876174119010308) ec87256_851_1_59 (ec87256_851_1_332 p) (ec87256_851_1_421 p)

@[reducible] noncomputable def ec87256_851_1_545 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) ec87256_851_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) ec87256_851_1_46 (ec87256_851_1_331 p) (ec87256_851_1_422 p)

@[reducible] noncomputable def ec87256_851_1_546 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1577058308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1577058308) ec87256_851_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_71 (ec87256_851_1_332 p) (ec87256_851_1_431 p)

@[reducible] noncomputable def ec87256_851_1_551 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec87256_851_1_74 (ec87256_851_1_525 p)

@[reducible] noncomputable def ec87256_851_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec87256_851_1_132 ec87256_851_1_541

@[reducible] noncomputable def ec87256_851_1_564 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_132 (ec87256_851_1_543 p)

@[reducible] noncomputable def ec87256_851_1_570 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec87256_851_1_78 (ec87256_851_1_545 p)

@[reducible] noncomputable def ec87256_851_1_571 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 876174119010308) ec87256_851_1_79 (ec87256_851_1_544 p)

@[reducible] noncomputable def ec87256_851_1_584 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_851_1_169 (ec87256_851_1_546 p)

@[reducible] noncomputable def ec87256_851_1_593 :
    Nat :=
  Nat.add ec87256_851_1_404 ec87256_851_1_445

/-! ## Channels -/

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

/-- Signed input encoding. -/
def y (i : p.Label) (j : Fin p.σ.n) := ∑ x, A j x * e.z i x

variable {P : PacketSys (G p.s ℤ)}

@[reducible] noncomputable def ec87256_2519_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_2519_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_19 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec87256_2519_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_2519_1_22 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_1 (OAI.NumberTheory.ABC.Effective.Params.Q p)

@[reducible] noncomputable def ec87256_2519_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_2519_1_9

@[reducible] noncomputable def ec87256_2519_1_26 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_1 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec87256_2519_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_2

@[reducible] noncomputable def ec87256_2519_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_2519_1_4

@[reducible] noncomputable def ec87256_2519_1_32 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_1 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec87256_2519_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_29

@[reducible] noncomputable def ec87256_2519_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_25

@[reducible] noncomputable def ec87256_2519_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_29

@[reducible] noncomputable def ec87256_2519_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_25

@[reducible] noncomputable def ec87256_2519_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2519_1_16

@[reducible] noncomputable def ec87256_2519_1_39 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_32 p)

@[reducible] noncomputable def ec87256_2519_1_41 :
    Nat :=
  ec87256_2519_1_35 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_42 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_26 p)

@[reducible] noncomputable def ec87256_2519_1_44 :
    Nat :=
  ec87256_2519_1_33 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_45 :
    Nat :=
  ec87256_2519_1_36 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_46 :
    Nat :=
  ec87256_2519_1_37 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_22 p)

@[reducible] noncomputable def ec87256_2519_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_28

@[reducible] noncomputable def ec87256_2519_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_2519_1_34

@[reducible] noncomputable def ec87256_2519_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec87256_2519_1_26 p)

@[reducible] noncomputable def ec87256_2519_1_54 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec87256_2519_1_45

@[reducible] noncomputable def ec87256_2519_1_55 :
    Nat :=
  ec87256_2519_1_33 ec87256_2519_1_4

@[reducible] noncomputable def ec87256_2519_1_57 :
    Nat :=
  ec87256_2519_1_37 ec87256_2519_1_9

@[reducible] noncomputable def ec87256_2519_1_60 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2519_1_44

@[reducible] noncomputable def ec87256_2519_1_61 :
    Nat :=
  ec87256_2519_1_35 ec87256_2519_1_9

@[reducible] noncomputable def ec87256_2519_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_49

@[reducible] noncomputable def ec87256_2519_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_53 p)

@[reducible] noncomputable def ec87256_2519_1_66 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_2519_1_61

@[reducible] noncomputable def ec87256_2519_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec87256_2519_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) (nat_lit 1) ec87256_2519_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1353049336013822579121605104))

@[reducible] noncomputable def ec87256_2519_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_63

@[reducible] noncomputable def ec87256_2519_1_70 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2519_1_57

@[reducible] noncomputable def ec87256_2519_1_72 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec87256_2519_1_60

@[reducible] noncomputable def ec87256_2519_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_69

@[reducible] noncomputable def ec87256_2519_1_75 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec87256_2519_1_70

@[reducible] noncomputable def ec87256_2519_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 (ec87256_2519_1_53 p)

@[reducible] noncomputable def ec87256_2519_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_74

@[reducible] noncomputable def ec87256_2519_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_76 p (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_2519_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_77

@[reducible] noncomputable def ec87256_2519_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 ec87256_2519_1_52 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_2519_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_71 (ec87256_2519_1_26 p)

@[reducible] noncomputable def ec87256_2519_1_86 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec87256_2519_1_79 p)

@[reducible] noncomputable def ec87256_2519_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec87256_2519_1_79 p)

@[reducible] noncomputable def ec87256_2519_1_88 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_81 p)

@[reducible] noncomputable def ec87256_2519_1_89 :
    Nat :=
  Nat.add ec87256_2519_1_66 ec87256_2519_1_46

@[reducible] noncomputable def ec87256_2519_1_91 :
    Nat :=
  Nat.add ec87256_2519_1_54 ec87256_2519_1_55

@[reducible] noncomputable def ec87256_2519_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec87256_2519_1_30

@[reducible] noncomputable def ec87256_2519_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_71 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_2519_1_27

@[reducible] noncomputable def ec87256_2519_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_80

@[reducible] noncomputable def ec87256_2519_1_95 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_76 p ec87256_2519_1_34

@[reducible] noncomputable def ec87256_2519_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_94

@[reducible] noncomputable def ec87256_2519_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_2519_1_90

@[reducible] noncomputable def ec87256_2519_1_98 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_93 p)

@[reducible] noncomputable def ec87256_2519_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_82 p ec87256_2519_1_24

@[reducible] noncomputable def ec87256_2519_1_100 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_71 (ec87256_2519_1_32 p) ec87256_2519_1_31

@[reducible] noncomputable def ec87256_2519_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_1 (ec87256_2519_1_92 p)

@[reducible] noncomputable def ec87256_2519_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_82 p ec87256_2519_1_30

@[reducible] noncomputable def ec87256_2519_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec87256_2519_1_81 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec87256_2519_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2519_1_99 p)

@[reducible] noncomputable def ec87256_2519_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_96

@[reducible] noncomputable def ec87256_2519_1_107 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2519_1_100 p)

@[reducible] noncomputable def ec87256_2519_1_111 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_99 p)

@[reducible] noncomputable def ec87256_2519_1_112 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_101 p)

@[reducible] noncomputable def ec87256_2519_1_113 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_102 p)

@[reducible] noncomputable def ec87256_2519_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_100 p)

@[reducible] noncomputable def ec87256_2519_1_115 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 (ec87256_2519_1_81 p)

@[reducible] noncomputable def ec87256_2519_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_105

@[reducible] noncomputable def ec87256_2519_1_117 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_104 p)

@[reducible] noncomputable def ec87256_2519_1_118 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_107 p)

@[reducible] noncomputable def ec87256_2519_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_116

@[reducible] noncomputable def ec87256_2519_1_122 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 ec87256_2519_1_90 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_2519_1_123 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec87256_2519_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec87256_2519_1_9 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec87256_2519_1_103 p)

@[reducible] noncomputable def ec87256_2519_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_121

@[reducible] noncomputable def ec87256_2519_1_128 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_115 p ec87256_2519_1_34

@[reducible] noncomputable def ec87256_2519_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_127

@[reducible] noncomputable def ec87256_2519_1_130 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_62 (ec87256_2519_1_81 p) (ec87256_2519_1_26 p)

@[reducible] noncomputable def ec87256_2519_1_132 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_115 p (ec87256_2519_1_53 p)

@[reducible] noncomputable def ec87256_2519_1_133 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2519_1_130 p)

@[reducible] noncomputable def ec87256_2519_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_129

@[reducible] noncomputable def ec87256_2519_1_136 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_132 p)

@[reducible] noncomputable def ec87256_2519_1_137 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_133 p)

@[reducible] noncomputable def ec87256_2519_1_138 :
    Nat :=
  Nat.add ec87256_2519_1_75 ec87256_2519_1_89

@[reducible] noncomputable def ec87256_2519_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_135

@[reducible] noncomputable def ec87256_2519_1_140 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 (ec87256_2519_1_122 p)

@[reducible] noncomputable def ec87256_2519_1_145 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec87256_2519_1_25 (ec87256_2519_1_123 p)

@[reducible] noncomputable def ec87256_2519_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_139

@[reducible] noncomputable def ec87256_2519_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_2 ec87256_2519_1_97 ec87256_2519_1_68

@[reducible] noncomputable def ec87256_2519_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_2519_1_143

@[reducible] noncomputable def ec87256_2519_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_146

@[reducible] noncomputable def ec87256_2519_1_153 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_140 p ec87256_2519_1_34

@[reducible] noncomputable def ec87256_2519_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_151

@[reducible] noncomputable def ec87256_2519_1_155 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_62 (ec87256_2519_1_122 p) (ec87256_2519_1_26 p)

@[reducible] noncomputable def ec87256_2519_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_154

@[reducible] noncomputable def ec87256_2519_1_157 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2519_1_155 p)

@[reducible] noncomputable def ec87256_2519_1_158 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_140 p (ec87256_2519_1_53 p)

@[reducible] noncomputable def ec87256_2519_1_159 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_115 p (ec87256_2519_1_95 p)

@[reducible] noncomputable def ec87256_2519_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_156

@[reducible] noncomputable def ec87256_2519_1_161 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_157 p)

@[reducible] noncomputable def ec87256_2519_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_160

@[reducible] noncomputable def ec87256_2519_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_28 ec87256_2519_1_16 ec87256_2519_1_148

@[reducible] noncomputable def ec87256_2519_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_162

@[reducible] noncomputable def ec87256_2519_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_165

@[reducible] noncomputable def ec87256_2519_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_2519_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec87256_2519_1_4 ec87256_2519_1_143 ec87256_2519_1_67

@[reducible] noncomputable def ec87256_2519_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_166

@[reducible] noncomputable def ec87256_2519_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_168

@[reducible] noncomputable def ec87256_2519_1_170 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_40 (ec87256_2519_1_22 p) (ec87256_2519_1_157 p)

@[reducible] noncomputable def ec87256_2519_1_171 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2519_1_76 p (ec87256_2519_1_153 p)

@[reducible] noncomputable def ec87256_2519_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_169

@[reducible] noncomputable def ec87256_2519_1_173 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2519_1_170 p)

@[reducible] noncomputable def ec87256_2519_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2519_1_29 ec87256_2519_1_167

@[reducible] noncomputable def ec87256_2519_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_172

@[reducible] noncomputable def ec87256_2519_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_175

@[reducible] noncomputable def ec87256_2519_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_179

@[reducible] noncomputable def ec87256_2519_1_181 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2519_1_180

@[reducible] noncomputable def ec87256_2519_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2519_1_180

@[reducible] noncomputable def ec87256_2519_1_183 :
    Nat :=
  ec87256_2519_1_182 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_184 :
    Nat :=
  ec87256_2519_1_181 (nat_lit 1)

@[reducible] noncomputable def ec87256_2519_1_185 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_2519_1_184

@[reducible] noncomputable def ec87256_2519_1_186 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_2

@[reducible] noncomputable def ec87256_2519_1_187 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_2

@[reducible] noncomputable def ec87256_2519_1_188 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_2519_1_183

@[reducible] noncomputable def ec87256_2519_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2519_1_184

@[reducible] noncomputable def ec87256_2519_1_190 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2519_1_187

@[reducible] noncomputable def ec87256_2519_1_191 :
    Nat :=
  Nat.mul (nat_lit 594) ec87256_2519_1_186

@[reducible] noncomputable def ec87256_2519_1_192 :
    Nat :=
  Nat.mul (nat_lit 405) ec87256_2519_1_186

@[reducible] noncomputable def ec87256_2519_1_193 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_28

@[reducible] noncomputable def ec87256_2519_1_194 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_28

@[reducible] noncomputable def ec87256_2519_1_196 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 96504355471734203628804415)) ec87256_2519_1_189

@[reducible] noncomputable def ec87256_2519_1_197 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_49

@[reducible] noncomputable def ec87256_2519_1_198 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_49

@[reducible] noncomputable def ec87256_2519_1_199 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_2519_1_194

@[reducible] noncomputable def ec87256_2519_1_200 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_63

@[reducible] noncomputable def ec87256_2519_1_201 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_2519_1_197

@[reducible] noncomputable def ec87256_2519_1_202 :
    Nat :=
  Nat.mul (nat_lit 2) ec87256_2519_1_198

@[reducible] noncomputable def ec87256_2519_1_203 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_63

@[reducible] noncomputable def ec87256_2519_1_204 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_49 (ec87256_2519_1_79 p) ec87256_2519_1_163

@[reducible] noncomputable def ec87256_2519_1_205 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_69

@[reducible] noncomputable def ec87256_2519_1_206 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_69

@[reducible] noncomputable def ec87256_2519_1_207 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_74

@[reducible] noncomputable def ec87256_2519_1_208 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_74

@[reducible] noncomputable def ec87256_2519_1_209 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_77

@[reducible] noncomputable def ec87256_2519_1_210 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_77

@[reducible] noncomputable def ec87256_2519_1_211 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_80

@[reducible] noncomputable def ec87256_2519_1_212 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_80

@[reducible] noncomputable def ec87256_2519_1_213 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_2519_1_212

@[reducible] noncomputable def ec87256_2519_1_214 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_94

@[reducible] noncomputable def ec87256_2519_1_215 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_94

@[reducible] noncomputable def ec87256_2519_1_216 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2519_1_211

@[reducible] noncomputable def ec87256_2519_1_217 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_96

@[reducible] noncomputable def ec87256_2519_1_218 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_96

@[reducible] noncomputable def ec87256_2519_1_219 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_105

@[reducible] noncomputable def ec87256_2519_1_220 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_105

@[reducible] noncomputable def ec87256_2519_1_221 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_116

@[reducible] noncomputable def ec87256_2519_1_222 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_116

@[reducible] noncomputable def ec87256_2519_1_223 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_121

@[reducible] noncomputable def ec87256_2519_1_224 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_121

@[reducible] noncomputable def ec87256_2519_1_225 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_127

@[reducible] noncomputable def ec87256_2519_1_226 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_127

@[reducible] noncomputable def ec87256_2519_1_227 :
    Nat :=
  Nat.mul (nat_lit 1000) ec87256_2519_1_226

@[reducible] noncomputable def ec87256_2519_1_228 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_129

@[reducible] noncomputable def ec87256_2519_1_229 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_129

@[reducible] noncomputable def ec87256_2519_1_230 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_135

@[reducible] noncomputable def ec87256_2519_1_231 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_135

@[reducible] noncomputable def ec87256_2519_1_232 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_139

@[reducible] noncomputable def ec87256_2519_1_235 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_139

@[reducible] noncomputable def ec87256_2519_1_236 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_146

@[reducible] noncomputable def ec87256_2519_1_237 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_146

@[reducible] noncomputable def ec87256_2519_1_238 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_151

@[reducible] noncomputable def ec87256_2519_1_239 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_151

@[reducible] noncomputable def ec87256_2519_1_240 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_154

@[reducible] noncomputable def ec87256_2519_1_241 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_154

@[reducible] noncomputable def ec87256_2519_1_242 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_156

@[reducible] noncomputable def ec87256_2519_1_243 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_156

@[reducible] noncomputable def ec87256_2519_1_244 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2519_1_243

@[reducible] noncomputable def ec87256_2519_1_245 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_160

@[reducible] noncomputable def ec87256_2519_1_246 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_160

@[reducible] noncomputable def ec87256_2519_1_247 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_162

@[reducible] noncomputable def ec87256_2519_1_248 :
    Nat :=
  Nat.mul (nat_lit 300) ec87256_2519_1_245

@[reducible] noncomputable def ec87256_2519_1_249 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_162

@[reducible] noncomputable def ec87256_2519_1_250 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_165

@[reducible] noncomputable def ec87256_2519_1_251 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2519_1_249

@[reducible] noncomputable def ec87256_2519_1_252 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_165

@[reducible] noncomputable def ec87256_2519_1_253 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_166

@[reducible] noncomputable def ec87256_2519_1_254 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87256_2519_1_252

@[reducible] noncomputable def ec87256_2519_1_255 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_2519_1_250

@[reducible] noncomputable def ec87256_2519_1_256 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_166

@[reducible] noncomputable def ec87256_2519_1_258 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_168

@[reducible] noncomputable def ec87256_2519_1_259 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_168

@[reducible] noncomputable def ec87256_2519_1_260 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_169

@[reducible] noncomputable def ec87256_2519_1_261 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2519_1_259

@[reducible] noncomputable def ec87256_2519_1_262 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_169

@[reducible] noncomputable def ec87256_2519_1_263 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_172

@[reducible] noncomputable def ec87256_2519_1_264 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_172

@[reducible] noncomputable def ec87256_2519_1_265 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_175

@[reducible] noncomputable def ec87256_2519_1_266 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_63 ec87256_2519_1_150 (ec87256_2519_1_204 p)

@[reducible] noncomputable def ec87256_2519_1_267 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_175

@[reducible] noncomputable def ec87256_2519_1_268 :
    Nat :=
  ec87256_2519_1_181 ec87256_2519_1_179

@[reducible] noncomputable def ec87256_2519_1_269 :
    Nat :=
  ec87256_2519_1_182 ec87256_2519_1_179

@[reducible] noncomputable def ec87256_2519_1_270 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2519_1_268

@[reducible] noncomputable def ec87256_2519_1_271 :
    Nat :=
  Nat.add ec87256_2519_1_186 ec87256_2519_1_193

@[reducible] noncomputable def ec87256_2519_1_272 :
    Nat :=
  Nat.add ec87256_2519_1_188 ec87256_2519_1_190

@[reducible] noncomputable def ec87256_2519_1_273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1401877325412260611205183)) ec87256_2519_1_272

@[reducible] noncomputable def ec87256_2519_1_274 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42221246506533966643199999)) ec87256_2519_1_271

@[reducible] noncomputable def ec87256_2519_1_275 :
    Nat :=
  Nat.add ec87256_2519_1_199 ec87256_2519_1_209

@[reducible] noncomputable def ec87256_2519_1_276 :
    Nat :=
  Nat.add ec87256_2519_1_208 ec87256_2519_1_203

@[reducible] noncomputable def ec87256_2519_1_277 :
    Nat :=
  Nat.add ec87256_2519_1_191 ec87256_2519_1_216

@[reducible] noncomputable def ec87256_2519_1_278 :
    Nat :=
  Nat.add ec87256_2519_1_217 ec87256_2519_1_185

@[reducible] noncomputable def ec87256_2519_1_279 :
    Nat :=
  ec87256_2519_1_3 ec87256_2519_1_276

@[reducible] noncomputable def ec87256_2519_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 164926744166148307199999)) ec87256_2519_1_277

@[reducible] noncomputable def ec87256_2519_1_282 :
    Nat :=
  Nat.add ec87256_2519_1_222 ec87256_2519_1_185

@[reducible] noncomputable def ec87256_2519_1_283 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_69 (ec87256_2519_1_112 p) (ec87256_2519_1_266 p)

@[reducible] noncomputable def ec87256_2519_1_284 :
    Nat :=
  Nat.add ec87256_2519_1_213 ec87256_2519_1_210

@[reducible] noncomputable def ec87256_2519_1_285 :
    Nat :=
  ec87256_2519_1_3 ec87256_2519_1_284

@[reducible] noncomputable def ec87256_2519_1_286 :
    Nat :=
  Nat.add ec87256_2519_1_235 ec87256_2519_1_185

@[reducible] noncomputable def ec87256_2519_1_288 :
    Nat :=
  Nat.add ec87256_2519_1_218 ec87256_2519_1_214

@[reducible] noncomputable def ec87256_2519_1_289 :
    Nat :=
  ec87256_2519_1_0 ec87256_2519_1_288

@[reducible] noncomputable def ec87256_2519_1_290 :
    Nat :=
  Nat.add ec87256_2519_1_201 ec87256_2519_1_235

@[reducible] noncomputable def ec87256_2519_1_291 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec87256_2519_1_290

@[reducible] noncomputable def ec87256_2519_1_292 :
    Nat :=
  Nat.add ec87256_2519_1_221 ec87256_2519_1_220

@[reducible] noncomputable def ec87256_2519_1_293 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_74 ec87256_2519_1_13 (ec87256_2519_1_283 p)

@[reducible] noncomputable def ec87256_2519_1_294 :
    Nat :=
  Nat.add ec87256_2519_1_239 ec87256_2519_1_205

@[reducible] noncomputable def ec87256_2519_1_295 :
    Nat :=
  ec87256_2519_1_8 ec87256_2519_1_292

@[reducible] noncomputable def ec87256_2519_1_296 :
    Nat :=
  Nat.add ec87256_2519_1_219 ec87256_2519_1_225

@[reducible] noncomputable def ec87256_2519_1_297 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_294

@[reducible] noncomputable def ec87256_2519_1_298 :
    Nat :=
  Nat.add ec87256_2519_1_200 ec87256_2519_1_246

@[reducible] noncomputable def ec87256_2519_1_299 :
    Nat :=
  ec87256_2519_1_8 ec87256_2519_1_296

@[reducible] noncomputable def ec87256_2519_1_300 :
    Nat :=
  ec87256_2519_1_3 ec87256_2519_1_298

@[reducible] noncomputable def ec87256_2519_1_301 :
    Nat :=
  Nat.add ec87256_2519_1_227 ec87256_2519_1_224

@[reducible] noncomputable def ec87256_2519_1_302 :
    Nat :=
  Nat.add ec87256_2519_1_223 ec87256_2519_1_228

@[reducible] noncomputable def ec87256_2519_1_303 :
    Nat :=
  ec87256_2519_1_10 ec87256_2519_1_301

@[reducible] noncomputable def ec87256_2519_1_304 :
    Nat :=
  ec87256_2519_1_10 ec87256_2519_1_302

@[reducible] noncomputable def ec87256_2519_1_305 :
    Nat :=
  Nat.add ec87256_2519_1_206 ec87256_2519_1_256

@[reducible] noncomputable def ec87256_2519_1_306 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_305

@[reducible] noncomputable def ec87256_2519_1_307 :
    Nat :=
  Nat.add ec87256_2519_1_267 ec87256_2519_1_202

@[reducible] noncomputable def ec87256_2519_1_308 :
    Nat :=
  Nat.add ec87256_2519_1_192 ec87256_2519_1_270

@[reducible] noncomputable def ec87256_2519_1_309 :
    Nat :=
  Nat.add ec87256_2519_1_232 ec87256_2519_1_230

@[reducible] noncomputable def ec87256_2519_1_310 :
    Nat :=
  Nat.add ec87256_2519_1_215 ec87256_2519_1_250

@[reducible] noncomputable def ec87256_2519_1_311 :
    Nat :=
  Nat.add ec87256_2519_1_231 ec87256_2519_1_237

@[reducible] noncomputable def ec87256_2519_1_312 :
    Nat :=
  ec87256_2519_1_0 ec87256_2519_1_310

@[reducible] noncomputable def ec87256_2519_1_313 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_77 ec87256_2519_1_14 (ec87256_2519_1_293 p)

@[reducible] noncomputable def ec87256_2519_1_314 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_307

@[reducible] noncomputable def ec87256_2519_1_315 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_309

@[reducible] noncomputable def ec87256_2519_1_316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec87256_2519_1_308

@[reducible] noncomputable def ec87256_2519_1_317 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_311

@[reducible] noncomputable def ec87256_2519_1_318 :
    Nat :=
  Nat.add ec87256_2519_1_238 ec87256_2519_1_241

@[reducible] noncomputable def ec87256_2519_1_319 :
    Nat :=
  Nat.add ec87256_2519_1_248 ec87256_2519_1_242

@[reducible] noncomputable def ec87256_2519_1_320 :
    Nat :=
  Nat.add ec87256_2519_1_229 ec87256_2519_1_269

@[reducible] noncomputable def ec87256_2519_1_321 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14073748835511322214399)) ec87256_2519_1_319

@[reducible] noncomputable def ec87256_2519_1_322 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_80 ec87256_2519_1_18 (ec87256_2519_1_313 p)

@[reducible] noncomputable def ec87256_2519_1_323 :
    Nat :=
  Nat.add ec87256_2519_1_254 ec87256_2519_1_247

@[reducible] noncomputable def ec87256_2519_1_324 :
    Nat :=
  Nat.add ec87256_2519_1_240 ec87256_2519_1_265

@[reducible] noncomputable def ec87256_2519_1_325 :
    Nat :=
  Nat.add ec87256_2519_1_275 ec87256_2519_1_207

@[reducible] noncomputable def ec87256_2519_1_326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 21474836479999)) ec87256_2519_1_323

@[reducible] noncomputable def ec87256_2519_1_327 :
    Nat :=
  Nat.add ec87256_2519_1_253 ec87256_2519_1_255

@[reducible] noncomputable def ec87256_2519_1_328 :
    Nat :=
  ec87256_2519_1_3 ec87256_2519_1_325

@[reducible] noncomputable def ec87256_2519_1_329 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_324

@[reducible] noncomputable def ec87256_2519_1_330 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_327

@[reducible] noncomputable def ec87256_2519_1_331 :
    Nat :=
  Nat.add ec87256_2519_1_250 ec87256_2519_1_263

@[reducible] noncomputable def ec87256_2519_1_332 :
    Nat :=
  ec87256_2519_1_10 ec87256_2519_1_331

@[reducible] noncomputable def ec87256_2519_1_333 :
    Nat :=
  Nat.add ec87256_2519_1_260 ec87256_2519_1_264

@[reducible] noncomputable def ec87256_2519_1_334 :
    Nat :=
  Nat.add ec87256_2519_1_244 ec87256_2519_1_278

@[reducible] noncomputable def ec87256_2519_1_335 :
    Nat :=
  ec87256_2519_1_0 ec87256_2519_1_334

@[reducible] noncomputable def ec87256_2519_1_336 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_94 (ec87256_2519_1_118 p) (ec87256_2519_1_322 p)

@[reducible] noncomputable def ec87256_2519_1_337 :
    Nat :=
  Nat.add ec87256_2519_1_251 ec87256_2519_1_282

@[reducible] noncomputable def ec87256_2519_1_338 :
    Nat :=
  ec87256_2519_1_8 ec87256_2519_1_337

@[reducible] noncomputable def ec87256_2519_1_339 :
    Nat :=
  Nat.add ec87256_2519_1_261 ec87256_2519_1_286

@[reducible] noncomputable def ec87256_2519_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec87256_2519_1_339

@[reducible] noncomputable def ec87256_2519_1_341 :
    Nat :=
  Nat.add ec87256_2519_1_236 ec87256_2519_1_318

@[reducible] noncomputable def ec87256_2519_1_342 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_96 (ec87256_2519_1_100 p) (ec87256_2519_1_336 p)

@[reducible] noncomputable def ec87256_2519_1_343 :
    Nat :=
  ec87256_2519_1_7 ec87256_2519_1_341

@[reducible] noncomputable def ec87256_2519_1_344 :
    Nat :=
  Nat.add ec87256_2519_1_274 ec87256_2519_1_291

@[reducible] noncomputable def ec87256_2519_1_345 :
    Nat :=
  Nat.add ec87256_2519_1_273 ec87256_2519_1_304

@[reducible] noncomputable def ec87256_2519_1_346 :
    Nat :=
  Nat.add ec87256_2519_1_320 ec87256_2519_1_262

@[reducible] noncomputable def ec87256_2519_1_347 :
    Nat :=
  Nat.add ec87256_2519_1_281 ec87256_2519_1_300

@[reducible] noncomputable def ec87256_2519_1_348 :
    Nat :=
  ec87256_2519_1_10 ec87256_2519_1_346

@[reducible] noncomputable def ec87256_2519_1_349 :
    Nat :=
  Nat.add ec87256_2519_1_297 ec87256_2519_1_289

@[reducible] noncomputable def ec87256_2519_1_350 :
    Nat :=
  Nat.add ec87256_2519_1_314 ec87256_2519_1_279

@[reducible] noncomputable def ec87256_2519_1_351 :
    Nat :=
  Nat.add ec87256_2519_1_333 ec87256_2519_1_258

@[reducible] noncomputable def ec87256_2519_1_352 :
    Nat :=
  Nat.add ec87256_2519_1_340 ec87256_2519_1_196

@[reducible] noncomputable def ec87256_2519_1_353 :
    Nat :=
  ec87256_2519_1_10 ec87256_2519_1_351

@[reducible] noncomputable def ec87256_2519_1_354 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_105 (ec87256_2519_1_117 p) (ec87256_2519_1_342 p)

@[reducible] noncomputable def ec87256_2519_1_355 :
    Nat :=
  Nat.add ec87256_2519_1_295 ec87256_2519_1_303

@[reducible] noncomputable def ec87256_2519_1_356 :
    Nat :=
  Nat.add ec87256_2519_1_312 ec87256_2519_1_299

@[reducible] noncomputable def ec87256_2519_1_357 :
    Nat :=
  Nat.add ec87256_2519_1_306 ec87256_2519_1_315

@[reducible] noncomputable def ec87256_2519_1_358 :
    Nat :=
  Nat.add ec87256_2519_1_328 ec87256_2519_1_285

@[reducible] noncomputable def ec87256_2519_1_359 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_116 (ec87256_2519_1_99 p) (ec87256_2519_1_354 p)

@[reducible] noncomputable def ec87256_2519_1_361 :
    Nat :=
  Nat.add ec87256_2519_1_332 ec87256_2519_1_316

@[reducible] noncomputable def ec87256_2519_1_362 :
    Nat :=
  Nat.add ec87256_2519_1_321 ec87256_2519_1_326

@[reducible] noncomputable def ec87256_2519_1_363 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_121 (ec87256_2519_1_98 p) (ec87256_2519_1_359 p)

@[reducible] noncomputable def ec87256_2519_1_364 :
    Nat :=
  Nat.add ec87256_2519_1_330 ec87256_2519_1_329

@[reducible] noncomputable def ec87256_2519_1_365 :
    Nat :=
  Nat.add ec87256_2519_1_317 ec87256_2519_1_335

@[reducible] noncomputable def ec87256_2519_1_366 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_127 (ec87256_2519_1_19 p) (ec87256_2519_1_363 p)

@[reducible] noncomputable def ec87256_2519_1_367 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_129 (ec87256_2519_1_20 p) (ec87256_2519_1_366 p)

@[reducible] noncomputable def ec87256_2519_1_368 :
    Nat :=
  Nat.add ec87256_2519_1_338 ec87256_2519_1_343

@[reducible] noncomputable def ec87256_2519_1_369 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_135) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_135 (ec87256_2519_1_137 p) (ec87256_2519_1_367 p)

@[reducible] noncomputable def ec87256_2519_1_370 :
    Nat :=
  Nat.add ec87256_2519_1_344 ec87256_2519_1_350

@[reducible] noncomputable def ec87256_2519_1_371 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_139 (ec87256_2519_1_132 p) (ec87256_2519_1_369 p)

@[reducible] noncomputable def ec87256_2519_1_372 :
    Nat :=
  Nat.add ec87256_2519_1_352 ec87256_2519_1_345

@[reducible] noncomputable def ec87256_2519_1_373 :
    Nat :=
  Nat.add ec87256_2519_1_353 ec87256_2519_1_348

@[reducible] noncomputable def ec87256_2519_1_374 :
    Nat :=
  Nat.add ec87256_2519_1_349 ec87256_2519_1_355

@[reducible] noncomputable def ec87256_2519_1_375 :
    Nat :=
  Nat.add ec87256_2519_1_358 ec87256_2519_1_347

@[reducible] noncomputable def ec87256_2519_1_376 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_146 (ec87256_2519_1_173 p) (ec87256_2519_1_371 p)

@[reducible] noncomputable def ec87256_2519_1_377 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_151 (ec87256_2519_1_47 p) (ec87256_2519_1_376 p)

@[reducible] noncomputable def ec87256_2519_1_378 :
    Nat :=
  Nat.add ec87256_2519_1_357 ec87256_2519_1_362

@[reducible] noncomputable def ec87256_2519_1_379 :
    Nat :=
  Nat.add ec87256_2519_1_356 ec87256_2519_1_365

@[reducible] noncomputable def ec87256_2519_1_380 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_154 (ec87256_2519_1_161 p) (ec87256_2519_1_377 p)

@[reducible] noncomputable def ec87256_2519_1_381 :
    Nat :=
  Nat.add ec87256_2519_1_364 ec87256_2519_1_361

@[reducible] noncomputable def ec87256_2519_1_382 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_156 (ec87256_2519_1_114 p) (ec87256_2519_1_380 p)

@[reducible] noncomputable def ec87256_2519_1_383 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_160 (ec87256_2519_1_39 p) (ec87256_2519_1_382 p)

@[reducible] noncomputable def ec87256_2519_1_384 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_162 (ec87256_2519_1_111 p) (ec87256_2519_1_383 p)

@[reducible] noncomputable def ec87256_2519_1_385 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_165 (ec87256_2519_1_42 p) (ec87256_2519_1_384 p)

@[reducible] noncomputable def ec87256_2519_1_386 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_166 (ec87256_2519_1_113 p) (ec87256_2519_1_385 p)

@[reducible] noncomputable def ec87256_2519_1_387 :
    Nat :=
  Nat.add ec87256_2519_1_368 ec87256_2519_1_373

@[reducible] noncomputable def ec87256_2519_1_388 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_168 (ec87256_2519_1_136 p) (ec87256_2519_1_386 p)

@[reducible] noncomputable def ec87256_2519_1_389 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_169 (ec87256_2519_1_88 p) (ec87256_2519_1_388 p)

@[reducible] noncomputable def ec87256_2519_1_390 :
    Nat :=
  Nat.add ec87256_2519_1_370 ec87256_2519_1_375

@[reducible] noncomputable def ec87256_2519_1_391 :
    Nat :=
  Nat.add ec87256_2519_1_372 ec87256_2519_1_374

@[reducible] noncomputable def ec87256_2519_1_392 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_172 (ec87256_2519_1_65 p) (ec87256_2519_1_389 p)

@[reducible] noncomputable def ec87256_2519_1_393 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_175 (ec87256_2519_1_158 p) (ec87256_2519_1_392 p)

@[reducible] noncomputable def ec87256_2519_1_394 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1353049336013822579121605104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1353049336013822579121605104) ec87256_2519_1_179) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1353049336013822579121605104) ec87256_2519_1_179 ec87256_2519_1_17 (ec87256_2519_1_393 p)

@[reducible] noncomputable def ec87256_2519_1_397 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1353049336013822579121605104) ec87256_2519_1_180 (ec87256_2519_1_394 p)

@[reducible] noncomputable def ec87256_2519_1_410 :
    Nat :=
  Nat.add ec87256_2519_1_378 ec87256_2519_1_381

@[reducible] noncomputable def ec87256_2519_1_412 :
    Nat :=
  Nat.add ec87256_2519_1_379 ec87256_2519_1_387

@[reducible] noncomputable def ec87256_2519_1_413 :
    Nat :=
  Nat.add ec87256_2519_1_391 ec87256_2519_1_410

@[reducible] noncomputable def ec87256_2519_1_414 :
    Nat :=
  Nat.add ec87256_2519_1_390 ec87256_2519_1_412

@[reducible] noncomputable def ec87256_2610_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_27 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec87256_2610_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_2610_1_17

@[reducible] noncomputable def ec87256_2610_1_30 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_16 (OAI.NumberTheory.ABC.Effective.Params.Q p)

@[reducible] noncomputable def ec87256_2610_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_0

@[reducible] noncomputable def ec87256_2610_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_2610_1_15

@[reducible] noncomputable def ec87256_2610_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_2610_1_3

@[reducible] noncomputable def ec87256_2610_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_7

@[reducible] noncomputable def ec87256_2610_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_4

@[reducible] noncomputable def ec87256_2610_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_5

@[reducible] noncomputable def ec87256_2610_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_18

@[reducible] noncomputable def ec87256_2610_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec87256_2610_1_20

@[reducible] noncomputable def ec87256_2610_1_45 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_16 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec87256_2610_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_2610_1_8

@[reducible] noncomputable def ec87256_2610_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_2610_1_2

@[reducible] noncomputable def ec87256_2610_1_48 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_16 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec87256_2610_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_47

@[reducible] noncomputable def ec87256_2610_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2610_1_25

@[reducible] noncomputable def ec87256_2610_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec87256_2610_1_22

@[reducible] noncomputable def ec87256_2610_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_42

@[reducible] noncomputable def ec87256_2610_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_42

@[reducible] noncomputable def ec87256_2610_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2610_1_23

@[reducible] noncomputable def ec87256_2610_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2610_1_25

@[reducible] noncomputable def ec87256_2610_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec87256_2610_1_24

@[reducible] noncomputable def ec87256_2610_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec87256_2610_1_27 p)

@[reducible] noncomputable def ec87256_2610_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_47

@[reducible] noncomputable def ec87256_2610_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_39

@[reducible] noncomputable def ec87256_2610_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_2610_1_46

@[reducible] noncomputable def ec87256_2610_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_41

@[reducible] noncomputable def ec87256_2610_1_63 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_48 p)

@[reducible] noncomputable def ec87256_2610_1_64 :
    Nat :=
  ec87256_2610_1_53 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_2610_1_32

@[reducible] noncomputable def ec87256_2610_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_30 p)

@[reducible] noncomputable def ec87256_2610_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_45 p)

@[reducible] noncomputable def ec87256_2610_1_68 :
    Nat :=
  ec87256_2610_1_52 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_36

@[reducible] noncomputable def ec87256_2610_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_2610_1_29

@[reducible] noncomputable def ec87256_2610_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_35

@[reducible] noncomputable def ec87256_2610_1_72 :
    Nat :=
  ec87256_2610_1_49 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec87256_2610_1_36

@[reducible] noncomputable def ec87256_2610_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_31

@[reducible] noncomputable def ec87256_2610_1_75 :
    Nat :=
  ec87256_2610_1_58 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_2610_1_33

@[reducible] noncomputable def ec87256_2610_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_69

@[reducible] noncomputable def ec87256_2610_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_76

@[reducible] noncomputable def ec87256_2610_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_65

@[reducible] noncomputable def ec87256_2610_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_65

@[reducible] noncomputable def ec87256_2610_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_70

@[reducible] noncomputable def ec87256_2610_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_61

@[reducible] noncomputable def ec87256_2610_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec87256_2610_1_59

@[reducible] noncomputable def ec87256_2610_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_76

@[reducible] noncomputable def ec87256_2610_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_70

@[reducible] noncomputable def ec87256_2610_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_69

@[reducible] noncomputable def ec87256_2610_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_61

@[reducible] noncomputable def ec87256_2610_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec87256_2610_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec87256_2610_1_69

@[reducible] noncomputable def ec87256_2610_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_62

@[reducible] noncomputable def ec87256_2610_1_99 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec87256_2610_1_75

@[reducible] noncomputable def ec87256_2610_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_74

@[reducible] noncomputable def ec87256_2610_1_101 :
    Nat :=
  ec87256_2610_1_80 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_103 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec87256_2610_1_63 p)

@[reducible] noncomputable def ec87256_2610_1_104 :
    Nat :=
  ec87256_2610_1_78 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_71

@[reducible] noncomputable def ec87256_2610_1_106 :
    Nat :=
  Nat.mul (nat_lit 70) ec87256_2610_1_68

@[reducible] noncomputable def ec87256_2610_1_107 :
    Nat :=
  ec87256_2610_1_87 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_109 :
    Nat :=
  ec87256_2610_1_94 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_110 :
    Nat :=
  ec87256_2610_1_49 ec87256_2610_1_2

@[reducible] noncomputable def ec87256_2610_1_111 :
    Nat :=
  ec87256_2610_1_91 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2610_1_72

@[reducible] noncomputable def ec87256_2610_1_113 :
    Nat :=
  ec87256_2610_1_95 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_115 :
    Nat :=
  ec87256_2610_1_53 ec87256_2610_1_20

@[reducible] noncomputable def ec87256_2610_1_117 :
    Nat :=
  ec87256_2610_1_81 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_118 :
    Nat :=
  ec87256_2610_1_93 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_119 :
    Nat :=
  ec87256_2610_1_96 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_120 :
    Nat :=
  ec87256_2610_1_83 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_121 :
    Nat :=
  ec87256_2610_1_52 ec87256_2610_1_20

@[reducible] noncomputable def ec87256_2610_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_60

@[reducible] noncomputable def ec87256_2610_1_124 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec87256_2610_1_67 p)

@[reducible] noncomputable def ec87256_2610_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_98

@[reducible] noncomputable def ec87256_2610_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_105

@[reducible] noncomputable def ec87256_2610_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_105

@[reducible] noncomputable def ec87256_2610_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_98

@[reducible] noncomputable def ec87256_2610_1_129 :
    Nat :=
  ec87256_2610_1_94 ec87256_2610_1_17

@[reducible] noncomputable def ec87256_2610_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec87256_2610_1_131 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2610_1_115

@[reducible] noncomputable def ec87256_2610_1_132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec87256_2610_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec87256_2610_1_134 :
    Nat :=
  Nat.mul (nat_lit 20493) ec87256_2610_1_117

@[reducible] noncomputable def ec87256_2610_1_135 :
    Nat :=
  ec87256_2610_1_95 ec87256_2610_1_4

@[reducible] noncomputable def ec87256_2610_1_136 :
    Nat :=
  ec87256_2610_1_93 ec87256_2610_1_3

@[reducible] noncomputable def ec87256_2610_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec87256_2610_1_138 :
    Nat :=
  ec87256_2610_1_80 ec87256_2610_1_3

@[reducible] noncomputable def ec87256_2610_1_139 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_2610_1_113

@[reducible] noncomputable def ec87256_2610_1_140 :
    Nat :=
  ec87256_2610_1_91 ec87256_2610_1_8

@[reducible] noncomputable def ec87256_2610_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec87256_2610_1_142 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003422998303685258588717072))

@[reducible] noncomputable def ec87256_2610_1_143 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_2610_1_104

@[reducible] noncomputable def ec87256_2610_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_122

@[reducible] noncomputable def ec87256_2610_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_100

@[reducible] noncomputable def ec87256_2610_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec87256_2610_1_147 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_2610_1_101

@[reducible] noncomputable def ec87256_2610_1_148 :
    Nat :=
  ec87256_2610_1_126 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_149 :
    Nat :=
  ec87256_2610_1_87 ec87256_2610_1_17

@[reducible] noncomputable def ec87256_2610_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec87256_2610_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec87256_2610_1_152 :
    Nat :=
  ec87256_2610_1_128 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_153 :
    Nat :=
  Nat.mul (nat_lit 5865) ec87256_2610_1_119

@[reducible] noncomputable def ec87256_2610_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec87256_2610_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec87256_2610_1_155 :
    Nat :=
  ec87256_2610_1_83 ec87256_2610_1_15

@[reducible] noncomputable def ec87256_2610_1_156 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_2610_1_109

@[reducible] noncomputable def ec87256_2610_1_157 :
    Nat :=
  ec87256_2610_1_96 ec87256_2610_1_8

@[reducible] noncomputable def ec87256_2610_1_158 :
    Nat :=
  ec87256_2610_1_78 ec87256_2610_1_4

@[reducible] noncomputable def ec87256_2610_1_159 :
    Nat :=
  ec87256_2610_1_127 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_160 :
    Nat :=
  ec87256_2610_1_81 ec87256_2610_1_15

@[reducible] noncomputable def ec87256_2610_1_161 :
    Nat :=
  ec87256_2610_1_125 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec87256_2610_1_112

@[reducible] noncomputable def ec87256_2610_1_163 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) (nat_lit 1) (ec87256_2610_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699611162218800))

@[reducible] noncomputable def ec87256_2610_1_164 :
    Nat → Nat :=
  Nat.add ec87256_2610_1_139

@[reducible] noncomputable def ec87256_2610_1_167 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_2610_1_159

@[reducible] noncomputable def ec87256_2610_1_168 :
    Nat :=
  ec87256_2610_1_81 ec87256_2610_1_32

@[reducible] noncomputable def ec87256_2610_1_169 :
    Nat :=
  ec87256_2610_1_127 ec87256_2610_1_7

@[reducible] noncomputable def ec87256_2610_1_170 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2610_1_136

@[reducible] noncomputable def ec87256_2610_1_171 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2610_1_161

@[reducible] noncomputable def ec87256_2610_1_172 :
    Nat :=
  ec87256_2610_1_93 ec87256_2610_1_33

@[reducible] noncomputable def ec87256_2610_1_173 :
    Nat :=
  ec87256_2610_1_126 ec87256_2610_1_7

@[reducible] noncomputable def ec87256_2610_1_174 :
    Nat :=
  ec87256_2610_1_80 ec87256_2610_1_33

@[reducible] noncomputable def ec87256_2610_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_145

@[reducible] noncomputable def ec87256_2610_1_176 :
    Nat :=
  ec87256_2610_1_83 ec87256_2610_1_32

@[reducible] noncomputable def ec87256_2610_1_177 :
    Nat :=
  ec87256_2610_1_95 ec87256_2610_1_36

@[reducible] noncomputable def ec87256_2610_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_144

@[reducible] noncomputable def ec87256_2610_1_179 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2610_1_149

@[reducible] noncomputable def ec87256_2610_1_180 :
    Nat :=
  Nat.mul (nat_lit 439875) ec87256_2610_1_152

@[reducible] noncomputable def ec87256_2610_1_181 :
    Nat :=
  ec87256_2610_1_87 ec87256_2610_1_29

@[reducible] noncomputable def ec87256_2610_1_182 :
    Nat :=
  Nat.mul (nat_lit 594) ec87256_2610_1_129

@[reducible] noncomputable def ec87256_2610_1_183 :
    Nat :=
  ec87256_2610_1_125 ec87256_2610_1_18

@[reducible] noncomputable def ec87256_2610_1_184 :
    Nat :=
  ec87256_2610_1_96 ec87256_2610_1_46

@[reducible] noncomputable def ec87256_2610_1_185 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2610_1_158

@[reducible] noncomputable def ec87256_2610_1_186 :
    Nat :=
  ec87256_2610_1_91 ec87256_2610_1_46

@[reducible] noncomputable def ec87256_2610_1_187 :
    Nat :=
  ec87256_2610_1_128 ec87256_2610_1_18

@[reducible] noncomputable def ec87256_2610_1_188 :
    Nat :=
  ec87256_2610_1_94 ec87256_2610_1_29

@[reducible] noncomputable def ec87256_2610_1_189 :
    Nat :=
  ec87256_2610_1_78 ec87256_2610_1_36

@[reducible] noncomputable def ec87256_2610_1_190 :
    Nat :=
  Nat.mul (nat_lit 7) ec87256_2610_1_161

@[reducible] noncomputable def ec87256_2610_1_191 :
    Nat :=
  Nat.mul (nat_lit 20493) ec87256_2610_1_159

@[reducible] noncomputable def ec87256_2610_1_193 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_165 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec87256_2610_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_175

@[reducible] noncomputable def ec87256_2610_1_195 :
    Nat :=
  Nat.mul (nat_lit 12800) ec87256_2610_1_176

@[reducible] noncomputable def ec87256_2610_1_196 :
    Nat :=
  Nat.mul (nat_lit 300) ec87256_2610_1_184

@[reducible] noncomputable def ec87256_2610_1_197 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2610_1_186

@[reducible] noncomputable def ec87256_2610_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_178

@[reducible] noncomputable def ec87256_2610_1_199 :
    Nat :=
  ec87256_2610_1_126 ec87256_2610_1_35

@[reducible] noncomputable def ec87256_2610_1_200 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2610_1_189

@[reducible] noncomputable def ec87256_2610_1_201 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_2610_1_181

@[reducible] noncomputable def ec87256_2610_1_202 :
    Nat :=
  ec87256_2610_1_128 ec87256_2610_1_41

@[reducible] noncomputable def ec87256_2610_1_203 :
    Nat :=
  ec87256_2610_1_125 ec87256_2610_1_41

@[reducible] noncomputable def ec87256_2610_1_204 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_2610_1_168

@[reducible] noncomputable def ec87256_2610_1_205 :
    Nat :=
  Nat.add ec87256_2610_1_187 (nat_lit 0)

@[reducible] noncomputable def ec87256_2610_1_206 :
    Nat :=
  ec87256_2610_1_127 ec87256_2610_1_35

@[reducible] noncomputable def ec87256_2610_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec87256_2610_1_171

@[reducible] noncomputable def ec87256_2610_1_210 :
    Nat :=
  ec87256_2610_1_125 ec87256_2610_1_62

@[reducible] noncomputable def ec87256_2610_1_211 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_2610_1_206

@[reducible] noncomputable def ec87256_2610_1_212 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2610_1_199

@[reducible] noncomputable def ec87256_2610_1_213 :
    Nat :=
  Nat.mul (nat_lit 64) ec87256_2610_1_203

@[reducible] noncomputable def ec87256_2610_1_214 :
    Nat :=
  ec87256_2610_1_127 ec87256_2610_1_71

@[reducible] noncomputable def ec87256_2610_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_194

@[reducible] noncomputable def ec87256_2610_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_198

@[reducible] noncomputable def ec87256_2610_1_217 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_2610_1_202

@[reducible] noncomputable def ec87256_2610_1_218 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_165 (ec87256_2610_1_45 p)

@[reducible] noncomputable def ec87256_2610_1_219 :
    Nat :=
  ec87256_2610_1_126 ec87256_2610_1_71

@[reducible] noncomputable def ec87256_2610_1_220 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec87256_2610_1_205

@[reducible] noncomputable def ec87256_2610_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_215

@[reducible] noncomputable def ec87256_2610_1_222 :
    Nat :=
  Nat.mul (nat_lit 1280) ec87256_2610_1_219

@[reducible] noncomputable def ec87256_2610_1_223 :
    Nat :=
  Nat.add ec87256_2610_1_99 ec87256_2610_1_110

@[reducible] noncomputable def ec87256_2610_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_216

@[reducible] noncomputable def ec87256_2610_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_193 p ec87256_2610_1_34

@[reducible] noncomputable def ec87256_2610_1_227 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_193 p ec87256_2610_1_37

@[reducible] noncomputable def ec87256_2610_1_228 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec87256_2610_1_38

@[reducible] noncomputable def ec87256_2610_1_229 :
    Nat :=
  Nat.mul (nat_lit 64) ec87256_2610_1_210

@[reducible] noncomputable def ec87256_2610_1_230 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2610_1_225 p)

@[reducible] noncomputable def ec87256_2610_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_2610_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec87256_2610_1_15 ec87256_2610_1_22 ec87256_2610_1_132

@[reducible] noncomputable def ec87256_2610_1_233 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2610_1_227 p)

@[reducible] noncomputable def ec87256_2610_1_234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_2610_1_7 ec87256_2610_1_23 ec87256_2610_1_151

@[reducible] noncomputable def ec87256_2610_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_221

@[reducible] noncomputable def ec87256_2610_1_237 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_225 p)

@[reducible] noncomputable def ec87256_2610_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_224

@[reducible] noncomputable def ec87256_2610_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec87256_2610_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_227 p)

@[reducible] noncomputable def ec87256_2610_1_241 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_233 p)

@[reducible] noncomputable def ec87256_2610_1_242 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_230 p)

@[reducible] noncomputable def ec87256_2610_1_243 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_165 (ec87256_2610_1_48 p) ec87256_2610_1_28

@[reducible] noncomputable def ec87256_2610_1_244 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_218 p ec87256_2610_1_43

@[reducible] noncomputable def ec87256_2610_1_245 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_218 p ec87256_2610_1_38

@[reducible] noncomputable def ec87256_2610_1_246 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_16 (ec87256_2610_1_228 p)

@[reducible] noncomputable def ec87256_2610_1_247 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2610_1_244 p)

@[reducible] noncomputable def ec87256_2610_1_249 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_0 ec87256_2610_1_59 (ec87256_2610_1_163 p)

@[reducible] noncomputable def ec87256_2610_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_236

@[reducible] noncomputable def ec87256_2610_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec87256_2610_1_239

@[reducible] noncomputable def ec87256_2610_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec87256_2610_1_239

@[reducible] noncomputable def ec87256_2610_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_238

@[reducible] noncomputable def ec87256_2610_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec87256_2610_1_239

@[reducible] noncomputable def ec87256_2610_1_256 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_2610_1_243 p)

@[reducible] noncomputable def ec87256_2610_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_2610_1_239

@[reducible] noncomputable def ec87256_2610_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_250

@[reducible] noncomputable def ec87256_2610_1_262 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_243 p)

@[reducible] noncomputable def ec87256_2610_1_263 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_244 p)

@[reducible] noncomputable def ec87256_2610_1_264 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_245 p)

@[reducible] noncomputable def ec87256_2610_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_250

@[reducible] noncomputable def ec87256_2610_1_266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec87256_2610_1_18 ec87256_2610_1_79 ec87256_2610_1_130

@[reducible] noncomputable def ec87256_2610_1_267 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_246 p)

@[reducible] noncomputable def ec87256_2610_1_268 :
    Nat :=
  Nat.add ec87256_2610_1_156 ec87256_2610_1_179

@[reducible] noncomputable def ec87256_2610_1_269 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_256 p)

@[reducible] noncomputable def ec87256_2610_1_270 :
    Nat :=
  Nat.add ec87256_2610_1_138 ec87256_2610_1_172

@[reducible] noncomputable def ec87256_2610_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_253

@[reducible] noncomputable def ec87256_2610_1_272 :
    Nat :=
  ec87256_2610_1_261 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_273 :
    Nat :=
  Nat.add ec87256_2610_1_147 ec87256_2610_1_170

@[reducible] noncomputable def ec87256_2610_1_274 :
    Nat :=
  ec87256_2610_1_164 ec87256_2610_1_185

@[reducible] noncomputable def ec87256_2610_1_275 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_247 p)

@[reducible] noncomputable def ec87256_2610_1_276 :
    Nat :=
  ec87256_2610_1_265 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_277 :
    Nat :=
  Nat.add ec87256_2610_1_177 ec87256_2610_1_158

@[reducible] noncomputable def ec87256_2610_1_278 :
    Nat :=
  Nat.add ec87256_2610_1_135 ec87256_2610_1_189

@[reducible] noncomputable def ec87256_2610_1_279 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec87256_2610_1_263 p)

@[reducible] noncomputable def ec87256_2610_1_280 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec87256_2610_1_262 p)

@[reducible] noncomputable def ec87256_2610_1_281 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_0

@[reducible] noncomputable def ec87256_2610_1_282 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_0

@[reducible] noncomputable def ec87256_2610_1_283 :
    Nat :=
  Nat.add ec87256_2610_1_196 ec87256_2610_1_140

@[reducible] noncomputable def ec87256_2610_1_284 :
    Nat :=
  ec87256_2610_1_164 ec87256_2610_1_200

@[reducible] noncomputable def ec87256_2610_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_271

@[reducible] noncomputable def ec87256_2610_1_286 :
    Nat :=
  Nat.add ec87256_2610_1_134 ec87256_2610_1_195

@[reducible] noncomputable def ec87256_2610_1_287 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87256_2610_1_276

@[reducible] noncomputable def ec87256_2610_1_288 :
    Nat :=
  Nat.add ec87256_2610_1_153 ec87256_2610_1_197

@[reducible] noncomputable def ec87256_2610_1_289 :
    Nat :=
  Nat.add ec87256_2610_1_204 ec87256_2610_1_155

@[reducible] noncomputable def ec87256_2610_1_290 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_270

@[reducible] noncomputable def ec87256_2610_1_291 :
    Nat :=
  ec87256_2610_1_13 ec87256_2610_1_277

@[reducible] noncomputable def ec87256_2610_1_292 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec87256_2610_1_268

@[reducible] noncomputable def ec87256_2610_1_293 :
    Nat :=
  ec87256_2610_1_13 ec87256_2610_1_278

@[reducible] noncomputable def ec87256_2610_1_294 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2610_1_282

@[reducible] noncomputable def ec87256_2610_1_295 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec87256_2610_1_281

@[reducible] noncomputable def ec87256_2610_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_285

@[reducible] noncomputable def ec87256_2610_1_298 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_2610_1_282

@[reducible] noncomputable def ec87256_2610_1_299 :
    Nat :=
  Nat.mul (nat_lit 70) ec87256_2610_1_282

@[reducible] noncomputable def ec87256_2610_1_300 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_31

@[reducible] noncomputable def ec87256_2610_1_301 :
    Nat :=
  Nat.add ec87256_2610_1_182 ec87256_2610_1_201

@[reducible] noncomputable def ec87256_2610_1_302 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_31

@[reducible] noncomputable def ec87256_2610_1_303 :
    Nat :=
  ec87256_2610_1_13 ec87256_2610_1_283

@[reducible] noncomputable def ec87256_2610_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec87256_2610_1_288

@[reducible] noncomputable def ec87256_2610_1_305 :
    Nat :=
  ec87256_2610_1_1 ec87256_2610_1_286

@[reducible] noncomputable def ec87256_2610_1_306 :
    Nat :=
  ec87256_2610_1_9 ec87256_2610_1_289

@[reducible] noncomputable def ec87256_2610_1_307 :
    Nat :=
  Nat.mul (nat_lit 1) ec87256_2610_1_300

@[reducible] noncomputable def ec87256_2610_1_308 :
    Nat :=
  Nat.add ec87256_2610_1_167 ec87256_2610_1_212

@[reducible] noncomputable def ec87256_2610_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_297

@[reducible] noncomputable def ec87256_2610_1_310 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_74

@[reducible] noncomputable def ec87256_2610_1_311 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_74

@[reducible] noncomputable def ec87256_2610_1_312 :
    Nat :=
  Nat.add ec87256_2610_1_217 ec87256_2610_1_190

@[reducible] noncomputable def ec87256_2610_1_313 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec87256_2610_1_244 p) ec87256_2610_1_88

@[reducible] noncomputable def ec87256_2610_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec87256_2610_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec87256_2610_1_32 ec87256_2610_1_24 ec87256_2610_1_231

@[reducible] noncomputable def ec87256_2610_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_2610_1_35 ec87256_2610_1_25 ec87256_2610_1_234

@[reducible] noncomputable def ec87256_2610_1_316 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_2610_1_302

@[reducible] noncomputable def ec87256_2610_1_317 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_301

@[reducible] noncomputable def ec87256_2610_1_318 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec87256_2610_1_30 p) (ec87256_2610_1_233 p)

@[reducible] noncomputable def ec87256_2610_1_319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629174706071142329)) ec87256_2610_1_294

@[reducible] noncomputable def ec87256_2610_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec87256_2610_1_79 ec87256_2610_1_251

@[reducible] noncomputable def ec87256_2610_1_321 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_100

@[reducible] noncomputable def ec87256_2610_1_322 :
    Nat :=
  Nat.add ec87256_2610_1_191 ec87256_2610_1_222

@[reducible] noncomputable def ec87256_2610_1_323 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_100

@[reducible] noncomputable def ec87256_2610_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_309

@[reducible] noncomputable def ec87256_2610_1_325 :
    Nat :=
  Nat.add ec87256_2610_1_180 ec87256_2610_1_229

@[reducible] noncomputable def ec87256_2610_1_326 :
    Nat :=
  ec87256_2610_1_9 ec87256_2610_1_308

@[reducible] noncomputable def ec87256_2610_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec87256_2610_1_312

@[reducible] noncomputable def ec87256_2610_1_328 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_2610_1_318 p)

@[reducible] noncomputable def ec87256_2610_1_329 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_145

@[reducible] noncomputable def ec87256_2610_1_330 :
    Nat :=
  Nat.add ec87256_2610_1_211 ec87256_2610_1_214

@[reducible] noncomputable def ec87256_2610_1_331 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_145

@[reducible] noncomputable def ec87256_2610_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_324

@[reducible] noncomputable def ec87256_2610_1_333 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_2610_1_332

@[reducible] noncomputable def ec87256_2610_1_334 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_322

@[reducible] noncomputable def ec87256_2610_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_2610_1_332

@[reducible] noncomputable def ec87256_2610_1_337 :
    Nat :=
  ec87256_2610_1_1 ec87256_2610_1_325

@[reducible] noncomputable def ec87256_2610_1_338 :
    Nat :=
  ec87256_2610_1_333 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_339 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_175

@[reducible] noncomputable def ec87256_2610_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec87256_2610_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec87256_2610_1_20 ec87256_2610_1_239 ec87256_2610_1_133

@[reducible] noncomputable def ec87256_2610_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_2610_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec87256_2610_1_3 ec87256_2610_1_239 ec87256_2610_1_137

@[reducible] noncomputable def ec87256_2610_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_2610_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec87256_2610_1_17 ec87256_2610_1_239 ec87256_2610_1_150

@[reducible] noncomputable def ec87256_2610_1_343 :
    Nat :=
  ec87256_2610_1_335 (nat_lit 1)

@[reducible] noncomputable def ec87256_2610_1_344 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_175

@[reducible] noncomputable def ec87256_2610_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_2610_1_336

@[reducible] noncomputable def ec87256_2610_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_2610_1_343

@[reducible] noncomputable def ec87256_2610_1_348 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_194

@[reducible] noncomputable def ec87256_2610_1_349 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_5

@[reducible] noncomputable def ec87256_2610_1_350 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_194

@[reducible] noncomputable def ec87256_2610_1_351 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_5

@[reducible] noncomputable def ec87256_2610_1_352 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_2610_1_343

@[reducible] noncomputable def ec87256_2610_1_353 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec87256_2610_1_338

@[reducible] noncomputable def ec87256_2610_1_355 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_2610_1_8) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec87256_2610_1_8 (ec87256_2610_1_262 p) ec87256_2610_1_141

@[reducible] noncomputable def ec87256_2610_1_356 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec87256_2610_1_345

@[reducible] noncomputable def ec87256_2610_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec87256_2610_1_65 ec87256_2610_1_314

@[reducible] noncomputable def ec87256_2610_1_361 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_5 (ec87256_2610_1_267 p) ec87256_2610_1_142

@[reducible] noncomputable def ec87256_2610_1_362 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_215

@[reducible] noncomputable def ec87256_2610_1_365 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_39

@[reducible] noncomputable def ec87256_2610_1_366 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_39

@[reducible] noncomputable def ec87256_2610_1_368 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_215

@[reducible] noncomputable def ec87256_2610_1_369 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4753689750855749575147782444941311)) ec87256_2610_1_347

@[reducible] noncomputable def ec87256_2610_1_370 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_221

@[reducible] noncomputable def ec87256_2610_1_371 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_60

@[reducible] noncomputable def ec87256_2610_1_372 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_60

@[reducible] noncomputable def ec87256_2610_1_373 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_221

@[reducible] noncomputable def ec87256_2610_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec87256_2610_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec87256_2610_1_71 ec87256_2610_1_22 ec87256_2610_1_315

@[reducible] noncomputable def ec87256_2610_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec87256_2610_1_42 ec87256_2610_1_340

@[reducible] noncomputable def ec87256_2610_1_379 :
    Nat :=
  ec87256_2610_1_265 ec87256_2610_1_236

@[reducible] noncomputable def ec87256_2610_1_380 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_122

@[reducible] noncomputable def ec87256_2610_1_381 :
    Nat :=
  Nat.mul (nat_lit 5) ec87256_2610_1_370

@[reducible] noncomputable def ec87256_2610_1_382 :
    Nat :=
  ec87256_2610_1_261 ec87256_2610_1_236

@[reducible] noncomputable def ec87256_2610_1_384 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_122

@[reducible] noncomputable def ec87256_2610_1_385 :
    Nat :=
  Nat.mul (nat_lit 6) ec87256_2610_1_373

@[reducible] noncomputable def ec87256_2610_1_387 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2610_1_379

@[reducible] noncomputable def ec87256_2610_1_388 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_144

@[reducible] noncomputable def ec87256_2610_1_389 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_144

@[reducible] noncomputable def ec87256_2610_1_390 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec87256_2610_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec87256_2610_1_33 ec87256_2610_1_25 ec87256_2610_1_341

@[reducible] noncomputable def ec87256_2610_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec87256_2610_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec87256_2610_1_29 ec87256_2610_1_24 ec87256_2610_1_342

@[reducible] noncomputable def ec87256_2610_1_392 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_178

@[reducible] noncomputable def ec87256_2610_1_393 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_178

@[reducible] noncomputable def ec87256_2610_1_394 :
    Nat :=
  Nat.add ec87256_2610_1_330 ec87256_2610_1_173

@[reducible] noncomputable def ec87256_2610_1_395 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_198

@[reducible] noncomputable def ec87256_2610_1_396 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_198

@[reducible] noncomputable def ec87256_2610_1_397 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_31 ec87256_2610_1_239 (ec87256_2610_1_249 p)

@[reducible] noncomputable def ec87256_2610_1_398 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec87256_2610_1_394

@[reducible] noncomputable def ec87256_2610_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_2610_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec87256_2610_1_2 ec87256_2610_1_336 ec87256_2610_1_154

@[reducible] noncomputable def ec87256_2610_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec87256_2610_1_41 ec87256_2610_1_239 ec87256_2610_1_266

@[reducible] noncomputable def ec87256_2610_1_401 :
    Nat :=
  Nat.add ec87256_2610_1_220 ec87256_2610_1_327

@[reducible] noncomputable def ec87256_2610_1_402 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2610_1_396

@[reducible] noncomputable def ec87256_2610_1_403 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_216

@[reducible] noncomputable def ec87256_2610_1_404 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_216

@[reducible] noncomputable def ec87256_2610_1_405 :
    Nat :=
  Nat.add ec87256_2610_1_337 ec87256_2610_1_208

@[reducible] noncomputable def ec87256_2610_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec87256_2610_1_4 ec87256_2610_1_345 ec87256_2610_1_146

@[reducible] noncomputable def ec87256_2610_1_408 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec87256_2610_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec87256_2610_1_46 (ec87256_2610_1_63 p) (ec87256_2610_1_355 p)

@[reducible] noncomputable def ec87256_2610_1_409 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_224

@[reducible] noncomputable def ec87256_2610_1_414 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_224

@[reducible] noncomputable def ec87256_2610_1_415 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87256_2610_1_403

@[reducible] noncomputable def ec87256_2610_1_416 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_2610_1_404

@[reducible] noncomputable def ec87256_2610_1_417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec87256_2610_1_105 ec87256_2610_1_374

@[reducible] noncomputable def ec87256_2610_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec87256_2610_1_70 ec87256_2610_1_391

@[reducible] noncomputable def ec87256_2610_1_431 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_238

@[reducible] noncomputable def ec87256_2610_1_433 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_238

@[reducible] noncomputable def ec87256_2610_1_435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec87256_2610_1_76 ec87256_2610_1_390

@[reducible] noncomputable def ec87256_2610_1_441 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_2610_1_431

@[reducible] noncomputable def ec87256_2610_1_442 :
    Nat :=
  Nat.add ec87256_2610_1_323 ec87256_2610_1_272

@[reducible] noncomputable def ec87256_2610_1_445 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_253

@[reducible] noncomputable def ec87256_2610_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_2610_1_47 ec87256_2610_1_399

@[reducible] noncomputable def ec87256_2610_1_448 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_253

@[reducible] noncomputable def ec87256_2610_1_449 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_271

@[reducible] noncomputable def ec87256_2610_1_450 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_271

@[reducible] noncomputable def ec87256_2610_1_451 :
    Nat :=
  Nat.add ec87256_2610_1_316 ec87256_2610_1_299

@[reducible] noncomputable def ec87256_2610_1_452 :
    Nat :=
  ec87256_2610_1_19 ec87256_2610_1_442

@[reducible] noncomputable def ec87256_2610_1_457 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_285

@[reducible] noncomputable def ec87256_2610_1_458 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec87256_2610_1_61 (ec87256_2610_1_408 p)

@[reducible] noncomputable def ec87256_2610_1_459 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_285

@[reducible] noncomputable def ec87256_2610_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_36) :=
  ec87256_2610_1_73 ec87256_2610_1_23 ec87256_2610_1_407

@[reducible] noncomputable def ec87256_2610_1_464 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_297

@[reducible] noncomputable def ec87256_2610_1_465 :
    Nat :=
  Nat.add ec87256_2610_1_295 ec87256_2610_1_329

@[reducible] noncomputable def ec87256_2610_1_466 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_297

@[reducible] noncomputable def ec87256_2610_1_467 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_309

@[reducible] noncomputable def ec87256_2610_1_468 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_309

@[reducible] noncomputable def ec87256_2610_1_469 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec87256_2610_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_73 (ec87256_2610_1_63 p) ec87256_2610_1_407

@[reducible] noncomputable def ec87256_2610_1_470 :
    Nat :=
  ec87256_2610_1_19 ec87256_2610_1_465

@[reducible] noncomputable def ec87256_2610_1_471 :
    Nat :=
  Nat.add ec87256_2610_1_331 ec87256_2610_1_321

@[reducible] noncomputable def ec87256_2610_1_472 :
    Nat :=
  ec87256_2610_1_333 ec87256_2610_1_324

@[reducible] noncomputable def ec87256_2610_1_473 :
    Nat :=
  Nat.add ec87256_2610_1_339 ec87256_2610_1_307

@[reducible] noncomputable def ec87256_2610_1_474 :
    Nat :=
  ec87256_2610_1_335 ec87256_2610_1_324

@[reducible] noncomputable def ec87256_2610_1_475 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_39 (ec87256_2610_1_242 p) (ec87256_2610_1_361 p)

@[reducible] noncomputable def ec87256_2610_1_476 :
    Nat :=
  Nat.add ec87256_2610_1_362 ec87256_2610_1_298

@[reducible] noncomputable def ec87256_2610_1_477 :
    Nat :=
  Nat.mul (nat_lit 6) ec87256_2610_1_472

@[reducible] noncomputable def ec87256_2610_1_478 :
    Nat :=
  ec87256_2610_1_19 ec87256_2610_1_471

@[reducible] noncomputable def ec87256_2610_1_480 :
    Nat :=
  Nat.add ec87256_2610_1_287 ec87256_2610_1_382

@[reducible] noncomputable def ec87256_2610_1_485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec87256_2610_1_97 ec87256_2610_1_463

@[reducible] noncomputable def ec87256_2610_1_488 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599)) ec87256_2610_1_480

@[reducible] noncomputable def ec87256_2610_1_490 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_2610_1_97 (ec87256_2610_1_469 p)

@[reducible] noncomputable def ec87256_2610_1_491 :
    Nat :=
  Nat.add ec87256_2610_1_385 ec87256_2610_1_311

@[reducible] noncomputable def ec87256_2610_1_497 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_491

@[reducible] noncomputable def ec87256_2610_1_498 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_74 (ec87256_2610_1_237 p) (ec87256_2610_1_397 p)

@[reducible] noncomputable def ec87256_2610_1_499 :
    Nat :=
  Nat.add ec87256_2610_1_368 ec87256_2610_1_350

@[reducible] noncomputable def ec87256_2610_1_500 :
    Nat :=
  Nat.add ec87256_2610_1_344 ec87256_2610_1_381

@[reducible] noncomputable def ec87256_2610_1_501 :
    Nat :=
  Nat.add ec87256_2610_1_348 ec87256_2610_1_370

@[reducible] noncomputable def ec87256_2610_1_502 :
    Nat :=
  Nat.add ec87256_2610_1_371 ec87256_2610_1_352

@[reducible] noncomputable def ec87256_2610_1_503 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_499

@[reducible] noncomputable def ec87256_2610_1_504 :
    Nat :=
  Nat.add ec87256_2610_1_372 ec87256_2610_1_366

@[reducible] noncomputable def ec87256_2610_1_505 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec87256_2610_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec87256_2610_1_62 (ec87256_2610_1_262 p) ec87256_2610_1_400

@[reducible] noncomputable def ec87256_2610_1_506 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_500

@[reducible] noncomputable def ec87256_2610_1_507 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_501

@[reducible] noncomputable def ec87256_2610_1_508 :
    Nat :=
  Nat.add ec87256_2610_1_388 ec87256_2610_1_351

@[reducible] noncomputable def ec87256_2610_1_509 :
    Nat :=
  Nat.add ec87256_2610_1_365 ec87256_2610_1_384

@[reducible] noncomputable def ec87256_2610_1_510 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_504

@[reducible] noncomputable def ec87256_2610_1_511 :
    Nat :=
  Nat.add ec87256_2610_1_334 ec87256_2610_1_398

@[reducible] noncomputable def ec87256_2610_1_512 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_509

@[reducible] noncomputable def ec87256_2610_1_513 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_508

@[reducible] noncomputable def ec87256_2610_1_514 :
    Nat :=
  Nat.add ec87256_2610_1_319 ec87256_2610_1_451

@[reducible] noncomputable def ec87256_2610_1_515 :
    Nat :=
  Nat.add ec87256_2610_1_349 ec87256_2610_1_414

@[reducible] noncomputable def ec87256_2610_1_517 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec87256_2610_1_98 (ec87256_2610_1_505 p)

@[reducible] noncomputable def ec87256_2610_1_523 :
    Nat :=
  Nat.add ec87256_2610_1_389 ec87256_2610_1_392

@[reducible] noncomputable def ec87256_2610_1_526 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_60 (ec87256_2610_1_225 p) (ec87256_2610_1_475 p)

@[reducible] noncomputable def ec87256_2610_1_528 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_515

@[reducible] noncomputable def ec87256_2610_1_529 :
    Nat :=
  Nat.add ec87256_2610_1_310 ec87256_2610_1_473

@[reducible] noncomputable def ec87256_2610_1_530 :
    Nat :=
  Nat.add ec87256_2610_1_353 ec87256_2610_1_459

@[reducible] noncomputable def ec87256_2610_1_531 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_529

@[reducible] noncomputable def ec87256_2610_1_532 :
    Nat :=
  ec87256_2610_1_12 ec87256_2610_1_530

@[reducible] noncomputable def ec87256_2610_1_533 :
    Nat :=
  Nat.add ec87256_2610_1_415 ec87256_2610_1_395

@[reducible] noncomputable def ec87256_2610_1_534 :
    Nat :=
  Nat.add ec87256_2610_1_467 ec87256_2610_1_352

@[reducible] noncomputable def ec87256_2610_1_535 :
    Nat :=
  Nat.add ec87256_2610_1_393 ec87256_2610_1_445

@[reducible] noncomputable def ec87256_2610_1_537 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25769803775)) ec87256_2610_1_533

@[reducible] noncomputable def ec87256_2610_1_538 :
    Nat :=
  Nat.add ec87256_2610_1_409 ec87256_2610_1_416

@[reducible] noncomputable def ec87256_2610_1_539 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_535

@[reducible] noncomputable def ec87256_2610_1_540 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_538

@[reducible] noncomputable def ec87256_2610_1_541 :
    Nat :=
  Nat.add ec87256_2610_1_450 ec87256_2610_1_404

@[reducible] noncomputable def ec87256_2610_1_542 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_100 (ec87256_2610_1_269 p) (ec87256_2610_1_498 p)

@[reducible] noncomputable def ec87256_2610_1_543 :
    Nat :=
  ec87256_2610_1_12 ec87256_2610_1_541

@[reducible] noncomputable def ec87256_2610_1_544 :
    Nat :=
  Nat.add ec87256_2610_1_387 ec87256_2610_1_476

@[reducible] noncomputable def ec87256_2610_1_545 :
    Nat :=
  ec87256_2610_1_6 ec87256_2610_1_544

@[reducible] noncomputable def ec87256_2610_1_547 :
    Nat :=
  Nat.add ec87256_2610_1_457 ec87256_2610_1_449

@[reducible] noncomputable def ec87256_2610_1_548 :
    Nat :=
  ec87256_2610_1_12 ec87256_2610_1_547

@[reducible] noncomputable def ec87256_2610_1_549 :
    Nat :=
  Nat.add ec87256_2610_1_477 ec87256_2610_1_433

@[reducible] noncomputable def ec87256_2610_1_550 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec87256_2610_1_549

@[reducible] noncomputable def ec87256_2610_1_551 :
    Nat :=
  Nat.add ec87256_2610_1_468 ec87256_2610_1_464

@[reducible] noncomputable def ec87256_2610_1_552 :
    Nat :=
  Nat.add ec87256_2610_1_369 ec87256_2610_1_513

@[reducible] noncomputable def ec87256_2610_1_553 :
    Nat :=
  Nat.add ec87256_2610_1_466 ec87256_2610_1_474

@[reducible] noncomputable def ec87256_2610_1_554 :
    Nat :=
  ec87256_2610_1_10 ec87256_2610_1_551

@[reducible] noncomputable def ec87256_2610_1_555 :
    Nat :=
  ec87256_2610_1_10 ec87256_2610_1_553

@[reducible] noncomputable def ec87256_2610_1_556 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_122 (ec87256_2610_1_328 p) (ec87256_2610_1_526 p)

@[reducible] noncomputable def ec87256_2610_1_557 :
    Nat :=
  Nat.add ec87256_2610_1_380 ec87256_2610_1_523

@[reducible] noncomputable def ec87256_2610_1_558 :
    Nat :=
  Nat.add ec87256_2610_1_441 ec87256_2610_1_502

@[reducible] noncomputable def ec87256_2610_1_559 :
    Nat :=
  ec87256_2610_1_11 ec87256_2610_1_557

@[reducible] noncomputable def ec87256_2610_1_560 :
    Nat :=
  Nat.add ec87256_2610_1_506 ec87256_2610_1_452

@[reducible] noncomputable def ec87256_2610_1_561 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_145) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_145 (ec87256_2610_1_243 p) (ec87256_2610_1_542 p)

@[reducible] noncomputable def ec87256_2610_1_565 :
    Nat :=
  Nat.add ec87256_2610_1_402 ec87256_2610_1_534

@[reducible] noncomputable def ec87256_2610_1_566 :
    Nat :=
  Nat.add ec87256_2610_1_503 ec87256_2610_1_488

@[reducible] noncomputable def ec87256_2610_1_567 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_144 (ec87256_2610_1_66 p) (ec87256_2610_1_556 p)

@[reducible] noncomputable def ec87256_2610_1_568 :
    Nat :=
  ec87256_2610_1_10 ec87256_2610_1_565

@[reducible] noncomputable def ec87256_2610_1_572 :
    Nat :=
  Nat.add ec87256_2610_1_528 ec87256_2610_1_510

@[reducible] noncomputable def ec87256_2610_1_573 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_175 (ec87256_2610_1_240 p) (ec87256_2610_1_561 p)

@[reducible] noncomputable def ec87256_2610_1_574 :
    Nat :=
  Nat.add ec87256_2610_1_545 ec87256_2610_1_470

@[reducible] noncomputable def ec87256_2610_1_575 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_178 (ec87256_2610_1_241 p) (ec87256_2610_1_567 p)

@[reducible] noncomputable def ec87256_2610_1_576 :
    Nat :=
  Nat.add ec87256_2610_1_531 ec87256_2610_1_514

@[reducible] noncomputable def ec87256_2610_1_579 :
    Nat :=
  Nat.add ec87256_2610_1_537 ec87256_2610_1_540

@[reducible] noncomputable def ec87256_2610_1_580 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_194) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_194 (ec87256_2610_1_275 p) (ec87256_2610_1_573 p)

@[reducible] noncomputable def ec87256_2610_1_581 :
    Nat :=
  Nat.add ec87256_2610_1_497 ec87256_2610_1_560

@[reducible] noncomputable def ec87256_2610_1_582 :
    Nat :=
  Nat.add ec87256_2610_1_478 ec87256_2610_1_566

@[reducible] noncomputable def ec87256_2610_1_584 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_198 (ec87256_2610_1_263 p) (ec87256_2610_1_575 p)

@[reducible] noncomputable def ec87256_2610_1_585 :
    Nat :=
  Nat.add ec87256_2610_1_550 ec87256_2610_1_539

@[reducible] noncomputable def ec87256_2610_1_588 :
    Nat :=
  Nat.add ec87256_2610_1_559 ec87256_2610_1_532

@[reducible] noncomputable def ec87256_2610_1_589 :
    Nat :=
  Nat.add ec87256_2610_1_512 ec87256_2610_1_568

@[reducible] noncomputable def ec87256_2610_1_590 :
    Nat :=
  Nat.add ec87256_2610_1_543 ec87256_2610_1_555

@[reducible] noncomputable def ec87256_2610_1_591 :
    Nat :=
  Nat.add ec87256_2610_1_548 ec87256_2610_1_554

@[reducible] noncomputable def ec87256_2610_1_592 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_216 (ec87256_2610_1_67 p) (ec87256_2610_1_584 p)

@[reducible] noncomputable def ec87256_2610_1_593 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_215 (ec87256_2610_1_244 p) (ec87256_2610_1_580 p)

@[reducible] noncomputable def ec87256_2610_1_595 :
    Nat :=
  Nat.add ec87256_2610_1_507 ec87256_2610_1_574

@[reducible] noncomputable def ec87256_2610_1_597 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_221) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_221 (ec87256_2610_1_27 p) (ec87256_2610_1_593 p)

@[reducible] noncomputable def ec87256_2610_1_599 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_224) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_224 (ec87256_2610_1_264 p) (ec87256_2610_1_592 p)

@[reducible] noncomputable def ec87256_2610_1_601 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699611162218800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699611162218800) ec87256_2610_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699611162218800) ec87256_2610_1_236 (ec87256_2610_1_263 p) (ec87256_2610_1_597 p)

@[reducible] noncomputable def ec87256_2610_1_603 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_238 (ec87256_2610_1_237 p) (ec87256_2610_1_599 p)

@[reducible] noncomputable def ec87256_2610_1_604 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699611162218800) ec87256_2610_1_250 (ec87256_2610_1_601 p)

@[reducible] noncomputable def ec87256_2610_1_618 :
    Nat :=
  Nat.add ec87256_2610_1_558 ec87256_2610_1_588

@[reducible] noncomputable def ec87256_2610_1_619 :
    Nat :=
  Nat.add ec87256_2610_1_552 ec87256_2610_1_591

@[reducible] noncomputable def ec87256_2610_1_620 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_253) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_253 (ec87256_2610_1_227 p) (ec87256_2610_1_603 p)

@[reducible] noncomputable def ec87256_2610_1_622 :
    Nat :=
  Nat.add ec87256_2610_1_572 ec87256_2610_1_579

@[reducible] noncomputable def ec87256_2610_1_624 :
    Nat :=
  Nat.add ec87256_2610_1_576 ec87256_2610_1_582

@[reducible] noncomputable def ec87256_2610_1_625 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_271 (ec87256_2610_1_269 p) (ec87256_2610_1_620 p)

@[reducible] noncomputable def ec87256_2610_1_626 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_285) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_285 (ec87256_2610_1_243 p) (ec87256_2610_1_625 p)

@[reducible] noncomputable def ec87256_2610_1_627 :
    Nat :=
  Nat.add ec87256_2610_1_585 ec87256_2610_1_590

@[reducible] noncomputable def ec87256_2610_1_628 :
    Nat :=
  Nat.add ec87256_2610_1_581 ec87256_2610_1_595

@[reducible] noncomputable def ec87256_2610_1_630 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_297 (ec87256_2610_1_275 p) (ec87256_2610_1_626 p)

@[reducible] noncomputable def ec87256_2610_1_631 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_309 (ec87256_2610_1_244 p) (ec87256_2610_1_630 p)

@[reducible] noncomputable def ec87256_2610_1_633 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003422998303685258588717072) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_324) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_324 (ec87256_2610_1_27 p) (ec87256_2610_1_631 p)

@[reducible] noncomputable def ec87256_2610_1_634 :
    Nat :=
  Nat.add ec87256_2610_1_589 ec87256_2610_1_618

@[reducible] noncomputable def ec87256_2610_1_638 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003422998303685258588717072) ec87256_2610_1_332 (ec87256_2610_1_633 p)

@[reducible] noncomputable def ec87256_2610_1_649 :
    Nat :=
  Nat.add ec87256_2610_1_619 ec87256_2610_1_622

@[reducible] noncomputable def ec87256_2610_1_651 :
    Nat :=
  Nat.add ec87256_2610_1_627 ec87256_2610_1_634

/-! ## Price data -/

variable {e A}
variable (net : Fold.Network p P (y e A))

open Classical in
def data : Cost.Data K p.σ p.Label where
  toLooseProbeData := e.toLooseProbeData
  D := net.D
  Minus := Box p.s net.start
  Plus := Box p.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R i j := net.leg i j * net.via
  det_ne i j := ((net.via_good i).trans (net.leg_good i j)).det_ne
  small i j row col := by
    rw [e.controlled.height]
    refine (((net.via_good i).trans (net.leg_good i j)).row.mono ?_).entry_le row col
    exact le_of_eq (by ring)

@[reducible] noncomputable def ec87256_5147_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_13 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec87256_5147_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_17 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec87256_5147_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_1 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec87256_5147_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_3

@[reducible] noncomputable def ec87256_5147_1_25 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_1 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec87256_5147_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_5147_1_4

@[reducible] noncomputable def ec87256_5147_1_27 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_1 (OAI.NumberTheory.ABC.Effective.Params.q p)

@[reducible] noncomputable def ec87256_5147_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_26

@[reducible] noncomputable def ec87256_5147_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_26

@[reducible] noncomputable def ec87256_5147_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec87256_5147_1_14

@[reducible] noncomputable def ec87256_5147_1_33 :
    Nat :=
  ec87256_5147_1_30 (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_34 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_20 p)

@[reducible] noncomputable def ec87256_5147_1_35 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_25 p)

@[reducible] noncomputable def ec87256_5147_1_36 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_27 p)

@[reducible] noncomputable def ec87256_5147_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_21

@[reducible] noncomputable def ec87256_5147_1_39 :
    Nat :=
  ec87256_5147_1_29 (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec87256_5147_1_31

@[reducible] noncomputable def ec87256_5147_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_5147_1_39

@[reducible] noncomputable def ec87256_5147_1_42 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) (nat_lit 1) ec87256_5147_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3171209381287236215575204))

@[reducible] noncomputable def ec87256_5147_1_43 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec87256_5147_1_33

@[reducible] noncomputable def ec87256_5147_1_44 :
    Nat :=
  ec87256_5147_1_29 ec87256_5147_1_4

@[reducible] noncomputable def ec87256_5147_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_38

@[reducible] noncomputable def ec87256_5147_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_45

@[reducible] noncomputable def ec87256_5147_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec87256_5147_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec87256_5147_1_48 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec87256_5147_1_41

@[reducible] noncomputable def ec87256_5147_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_46

@[reducible] noncomputable def ec87256_5147_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_52

@[reducible] noncomputable def ec87256_5147_1_54 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_49 (ec87256_5147_1_25 p)

@[reducible] noncomputable def ec87256_5147_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_53

@[reducible] noncomputable def ec87256_5147_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_49 (OAI.NumberTheory.ABC.Effective.Params.X p) ec87256_5147_1_23

@[reducible] noncomputable def ec87256_5147_1_57 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec87256_5147_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_55

@[reducible] noncomputable def ec87256_5147_1_59 :
    Nat :=
  Nat.add ec87256_5147_1_43 ec87256_5147_1_44

@[reducible] noncomputable def ec87256_5147_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_49 (OAI.NumberTheory.ABC.Effective.Params.H p) ec87256_5147_1_28

@[reducible] noncomputable def ec87256_5147_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.s p) ec87256_5147_1_28

@[reducible] noncomputable def ec87256_5147_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_3 ec87256_5147_1_31 ec87256_5147_1_42

@[reducible] noncomputable def ec87256_5147_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_58

@[reducible] noncomputable def ec87256_5147_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_60 p)

@[reducible] noncomputable def ec87256_5147_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_56 p)

@[reducible] noncomputable def ec87256_5147_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec87256_5147_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_49 (ec87256_5147_1_20 p) ec87256_5147_1_22

@[reducible] noncomputable def ec87256_5147_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_54 p ec87256_5147_1_24

@[reducible] noncomputable def ec87256_5147_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_1 (ec87256_5147_1_61 p)

@[reducible] noncomputable def ec87256_5147_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec87256_5147_1_54 p ec87256_5147_1_28

@[reducible] noncomputable def ec87256_5147_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_5147_1_68 p)

@[reducible] noncomputable def ec87256_5147_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_63

@[reducible] noncomputable def ec87256_5147_1_74 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec87256_5147_1_67 p)

@[reducible] noncomputable def ec87256_5147_1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_69 p)

@[reducible] noncomputable def ec87256_5147_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_70 p)

@[reducible] noncomputable def ec87256_5147_1_79 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_68 p)

@[reducible] noncomputable def ec87256_5147_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_67 p)

@[reducible] noncomputable def ec87256_5147_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_72

@[reducible] noncomputable def ec87256_5147_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_74 p)

@[reducible] noncomputable def ec87256_5147_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec87256_5147_1_71 p)

@[reducible] noncomputable def ec87256_5147_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_81

@[reducible] noncomputable def ec87256_5147_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_84

@[reducible] noncomputable def ec87256_5147_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_21 ec87256_5147_1_14 ec87256_5147_1_62

@[reducible] noncomputable def ec87256_5147_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_85

@[reducible] noncomputable def ec87256_5147_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_88

@[reducible] noncomputable def ec87256_5147_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_89

@[reducible] noncomputable def ec87256_5147_1_91 :
    Real :=
  ec87256_5147_1_49 ec87256_5147_1_57 ec87256_5147_1_19

@[reducible] noncomputable def ec87256_5147_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_90

@[reducible] noncomputable def ec87256_5147_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec87256_5147_1_91

@[reducible] noncomputable def ec87256_5147_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_92

@[reducible] noncomputable def ec87256_5147_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_94

@[reducible] noncomputable def ec87256_5147_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_95

@[reducible] noncomputable def ec87256_5147_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_38 ec87256_5147_1_16 ec87256_5147_1_87

@[reducible] noncomputable def ec87256_5147_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_96

@[reducible] noncomputable def ec87256_5147_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87256_5147_1_98

@[reducible] noncomputable def ec87256_5147_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87256_5147_1_98

@[reducible] noncomputable def ec87256_5147_1_101 :
    Nat :=
  ec87256_5147_1_99 (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_102 :
    Nat :=
  ec87256_5147_1_100 (nat_lit 1)

@[reducible] noncomputable def ec87256_5147_1_103 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_3

@[reducible] noncomputable def ec87256_5147_1_104 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_3

@[reducible] noncomputable def ec87256_5147_1_105 :
    Nat :=
  Nat.mul (nat_lit 69) ec87256_5147_1_104

@[reducible] noncomputable def ec87256_5147_1_106 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec87256_5147_1_103

@[reducible] noncomputable def ec87256_5147_1_107 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_21

@[reducible] noncomputable def ec87256_5147_1_108 :
    Nat :=
  Nat.add (nat_lit 0) ec87256_5147_1_103

@[reducible] noncomputable def ec87256_5147_1_109 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_21

@[reducible] noncomputable def ec87256_5147_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec87256_5147_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec87256_5147_1_4 ec87256_5147_1_91 ec87256_5147_1_47

@[reducible] noncomputable def ec87256_5147_1_111 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_5147_1_109

@[reducible] noncomputable def ec87256_5147_1_112 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_38

@[reducible] noncomputable def ec87256_5147_1_113 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_38

@[reducible] noncomputable def ec87256_5147_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 226182083137222213614404)) ec87256_5147_1_108

@[reducible] noncomputable def ec87256_5147_1_115 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_45

@[reducible] noncomputable def ec87256_5147_1_116 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_45

@[reducible] noncomputable def ec87256_5147_1_117 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_46

@[reducible] noncomputable def ec87256_5147_1_118 :
    Nat :=
  Nat.mul (nat_lit 256) ec87256_5147_1_115

@[reducible] noncomputable def ec87256_5147_1_119 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_46

@[reducible] noncomputable def ec87256_5147_1_120 :
    Nat :=
  Nat.mul (nat_lit 10) ec87256_5147_1_116

@[reducible] noncomputable def ec87256_5147_1_121 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_52

@[reducible] noncomputable def ec87256_5147_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_45 ec87256_5147_1_11 ec87256_5147_1_97

@[reducible] noncomputable def ec87256_5147_1_124 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_52

@[reducible] noncomputable def ec87256_5147_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec87256_5147_1_26 ec87256_5147_1_110

@[reducible] noncomputable def ec87256_5147_1_128 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_53

@[reducible] noncomputable def ec87256_5147_1_129 :
    Nat :=
  Nat.mul (nat_lit 594) ec87256_5147_1_124

@[reducible] noncomputable def ec87256_5147_1_130 :
    Nat :=
  Nat.mul (nat_lit 100) ec87256_5147_1_121

@[reducible] noncomputable def ec87256_5147_1_131 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_53

@[reducible] noncomputable def ec87256_5147_1_132 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_5147_1_131

@[reducible] noncomputable def ec87256_5147_1_133 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_55

@[reducible] noncomputable def ec87256_5147_1_134 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_55

@[reducible] noncomputable def ec87256_5147_1_135 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_58

@[reducible] noncomputable def ec87256_5147_1_136 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_5147_1_133

@[reducible] noncomputable def ec87256_5147_1_137 :
    Nat :=
  Nat.mul (nat_lit 300) ec87256_5147_1_134

@[reducible] noncomputable def ec87256_5147_1_138 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_58

@[reducible] noncomputable def ec87256_5147_1_139 :
    Nat :=
  Nat.mul (nat_lit 65536) ec87256_5147_1_135

@[reducible] noncomputable def ec87256_5147_1_140 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_63

@[reducible] noncomputable def ec87256_5147_1_141 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_63

@[reducible] noncomputable def ec87256_5147_1_142 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_72

@[reducible] noncomputable def ec87256_5147_1_143 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87256_5147_1_140

@[reducible] noncomputable def ec87256_5147_1_144 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_72

@[reducible] noncomputable def ec87256_5147_1_145 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_81

@[reducible] noncomputable def ec87256_5147_1_146 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_81

@[reducible] noncomputable def ec87256_5147_1_147 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_84

@[reducible] noncomputable def ec87256_5147_1_148 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_84

@[reducible] noncomputable def ec87256_5147_1_149 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_85

@[reducible] noncomputable def ec87256_5147_1_150 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_85

@[reducible] noncomputable def ec87256_5147_1_151 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_88

@[reducible] noncomputable def ec87256_5147_1_152 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_88

@[reducible] noncomputable def ec87256_5147_1_153 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_89

@[reducible] noncomputable def ec87256_5147_1_154 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_46 (ec87256_5147_1_36 p) ec87256_5147_1_122

@[reducible] noncomputable def ec87256_5147_1_155 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_89

@[reducible] noncomputable def ec87256_5147_1_156 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_90

@[reducible] noncomputable def ec87256_5147_1_157 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_90

@[reducible] noncomputable def ec87256_5147_1_158 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_92

@[reducible] noncomputable def ec87256_5147_1_159 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_92

@[reducible] noncomputable def ec87256_5147_1_160 :
    Nat :=
  Nat.mul (nat_lit 1000) ec87256_5147_1_159

@[reducible] noncomputable def ec87256_5147_1_161 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_94

@[reducible] noncomputable def ec87256_5147_1_162 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_94

@[reducible] noncomputable def ec87256_5147_1_163 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_95

@[reducible] noncomputable def ec87256_5147_1_164 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_95

@[reducible] noncomputable def ec87256_5147_1_165 :
    Nat :=
  ec87256_5147_1_99 ec87256_5147_1_96

@[reducible] noncomputable def ec87256_5147_1_166 :
    Nat :=
  ec87256_5147_1_100 ec87256_5147_1_96

@[reducible] noncomputable def ec87256_5147_1_167 :
    Nat :=
  Nat.mul (nat_lit 3) ec87256_5147_1_164

@[reducible] noncomputable def ec87256_5147_1_168 :
    Nat :=
  Nat.add ec87256_5147_1_111 ec87256_5147_1_113

@[reducible] noncomputable def ec87256_5147_1_169 :
    Nat :=
  Nat.add ec87256_5147_1_124 ec87256_5147_1_107

@[reducible] noncomputable def ec87256_5147_1_170 :
    Nat :=
  Nat.add ec87256_5147_1_120 ec87256_5147_1_112

@[reducible] noncomputable def ec87256_5147_1_171 :
    Nat :=
  Nat.add ec87256_5147_1_105 ec87256_5147_1_130

@[reducible] noncomputable def ec87256_5147_1_172 :
    Nat :=
  ec87256_5147_1_6 ec87256_5147_1_170

@[reducible] noncomputable def ec87256_5147_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 98956046499839999992319)) ec87256_5147_1_169

@[reducible] noncomputable def ec87256_5147_1_174 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_52 ec87256_5147_1_66 (ec87256_5147_1_154 p)

@[reducible] noncomputable def ec87256_5147_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3285649981439999999744)) ec87256_5147_1_171

@[reducible] noncomputable def ec87256_5147_1_176 :
    Nat :=
  Nat.add ec87256_5147_1_129 ec87256_5147_1_118

@[reducible] noncomputable def ec87256_5147_1_177 :
    Nat :=
  Nat.add ec87256_5147_1_101 ec87256_5147_1_148

@[reducible] noncomputable def ec87256_5147_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 386547056639999999969)) ec87256_5147_1_176

@[reducible] noncomputable def ec87256_5147_1_179 :
    Nat :=
  ec87256_5147_1_6 ec87256_5147_1_177

@[reducible] noncomputable def ec87256_5147_1_180 :
    Nat :=
  Nat.add ec87256_5147_1_137 ec87256_5147_1_128

@[reducible] noncomputable def ec87256_5147_1_181 :
    Nat :=
  Nat.add ec87256_5147_1_150 ec87256_5147_1_106

@[reducible] noncomputable def ec87256_5147_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32985348833279999999)) ec87256_5147_1_180

@[reducible] noncomputable def ec87256_5147_1_184 :
    Nat :=
  Nat.add ec87256_5147_1_153 ec87256_5147_1_106

@[reducible] noncomputable def ec87256_5147_1_185 :
    Nat :=
  Nat.add ec87256_5147_1_142 ec87256_5147_1_136

@[reducible] noncomputable def ec87256_5147_1_186 :
    Nat :=
  Nat.add ec87256_5147_1_143 ec87256_5147_1_138

@[reducible] noncomputable def ec87256_5147_1_187 :
    Nat :=
  Nat.add ec87256_5147_1_147 ec87256_5147_1_133

@[reducible] noncomputable def ec87256_5147_1_188 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 50331647999)) ec87256_5147_1_186

@[reducible] noncomputable def ec87256_5147_1_189 :
    Nat :=
  ec87256_5147_1_0 ec87256_5147_1_185

@[reducible] noncomputable def ec87256_5147_1_190 :
    Nat :=
  Nat.add ec87256_5147_1_146 ec87256_5147_1_141

@[reducible] noncomputable def ec87256_5147_1_191 :
    Nat :=
  ec87256_5147_1_6 ec87256_5147_1_187

@[reducible] noncomputable def ec87256_5147_1_192 :
    Nat :=
  ec87256_5147_1_5 ec87256_5147_1_190

@[reducible] noncomputable def ec87256_5147_1_193 :
    Nat :=
  Nat.add ec87256_5147_1_161 ec87256_5147_1_119

@[reducible] noncomputable def ec87256_5147_1_194 :
    Nat :=
  ec87256_5147_1_0 ec87256_5147_1_193

@[reducible] noncomputable def ec87256_5147_1_195 :
    Nat :=
  Nat.add ec87256_5147_1_149 ec87256_5147_1_145

@[reducible] noncomputable def ec87256_5147_1_196 :
    Nat :=
  Nat.add ec87256_5147_1_117 ec87256_5147_1_166

@[reducible] noncomputable def ec87256_5147_1_197 :
    Nat :=
  ec87256_5147_1_0 ec87256_5147_1_196

@[reducible] noncomputable def ec87256_5147_1_198 :
    Nat :=
  ec87256_5147_1_5 ec87256_5147_1_195

@[reducible] noncomputable def ec87256_5147_1_199 :
    Nat :=
  Nat.add ec87256_5147_1_168 ec87256_5147_1_102

@[reducible] noncomputable def ec87256_5147_1_200 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_53 (ec87256_5147_1_79 p) (ec87256_5147_1_174 p)

@[reducible] noncomputable def ec87256_5147_1_201 :
    Nat :=
  Nat.add ec87256_5147_1_155 ec87256_5147_1_151

@[reducible] noncomputable def ec87256_5147_1_202 :
    Nat :=
  ec87256_5147_1_6 ec87256_5147_1_199

@[reducible] noncomputable def ec87256_5147_1_203 :
    Nat :=
  Nat.add ec87256_5147_1_165 ec87256_5147_1_144

@[reducible] noncomputable def ec87256_5147_1_204 :
    Nat :=
  ec87256_5147_1_8 ec87256_5147_1_201

@[reducible] noncomputable def ec87256_5147_1_205 :
    Nat :=
  Nat.add ec87256_5147_1_152 ec87256_5147_1_158

@[reducible] noncomputable def ec87256_5147_1_206 :
    Nat :=
  ec87256_5147_1_0 ec87256_5147_1_203

@[reducible] noncomputable def ec87256_5147_1_207 :
    Nat :=
  ec87256_5147_1_8 ec87256_5147_1_205

@[reducible] noncomputable def ec87256_5147_1_208 :
    Nat :=
  Nat.add ec87256_5147_1_160 ec87256_5147_1_157

@[reducible] noncomputable def ec87256_5147_1_210 :
    Nat :=
  Nat.add ec87256_5147_1_156 ec87256_5147_1_163

@[reducible] noncomputable def ec87256_5147_1_211 :
    Nat :=
  ec87256_5147_1_7 ec87256_5147_1_208

@[reducible] noncomputable def ec87256_5147_1_212 :
    Nat :=
  ec87256_5147_1_7 ec87256_5147_1_210

@[reducible] noncomputable def ec87256_5147_1_213 :
    Nat :=
  Nat.add ec87256_5147_1_167 ec87256_5147_1_162

@[reducible] noncomputable def ec87256_5147_1_214 :
    Nat :=
  ec87256_5147_1_0 ec87256_5147_1_213

@[reducible] noncomputable def ec87256_5147_1_215 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_55 (ec87256_5147_1_35 p) (ec87256_5147_1_200 p)

@[reducible] noncomputable def ec87256_5147_1_216 :
    Nat :=
  Nat.add ec87256_5147_1_132 ec87256_5147_1_181

@[reducible] noncomputable def ec87256_5147_1_217 :
    Nat :=
  ec87256_5147_1_5 ec87256_5147_1_216

@[reducible] noncomputable def ec87256_5147_1_218 :
    Nat :=
  Nat.add ec87256_5147_1_139 ec87256_5147_1_184

@[reducible] noncomputable def ec87256_5147_1_219 :
    Nat :=
  ec87256_5147_1_8 ec87256_5147_1_218

@[reducible] noncomputable def ec87256_5147_1_220 :
    Nat :=
  Nat.add ec87256_5147_1_197 ec87256_5147_1_114

@[reducible] noncomputable def ec87256_5147_1_221 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_58 (ec87256_5147_1_80 p) (ec87256_5147_1_215 p)

@[reducible] noncomputable def ec87256_5147_1_222 :
    Nat :=
  Nat.add ec87256_5147_1_172 ec87256_5147_1_178

@[reducible] noncomputable def ec87256_5147_1_223 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_63 (ec87256_5147_1_34 p) (ec87256_5147_1_221 p)

@[reducible] noncomputable def ec87256_5147_1_224 :
    Nat :=
  Nat.add ec87256_5147_1_183 ec87256_5147_1_188

@[reducible] noncomputable def ec87256_5147_1_225 :
    Nat :=
  Nat.add ec87256_5147_1_179 ec87256_5147_1_202

@[reducible] noncomputable def ec87256_5147_1_226 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_72 (ec87256_5147_1_78 p) (ec87256_5147_1_223 p)

@[reducible] noncomputable def ec87256_5147_1_227 :
    Nat :=
  Nat.add ec87256_5147_1_192 ec87256_5147_1_207

@[reducible] noncomputable def ec87256_5147_1_228 :
    Nat :=
  Nat.add ec87256_5147_1_212 ec87256_5147_1_198

@[reducible] noncomputable def ec87256_5147_1_229 :
    Nat :=
  Nat.add ec87256_5147_1_211 ec87256_5147_1_214

@[reducible] noncomputable def ec87256_5147_1_230 :
    Nat :=
  Nat.add ec87256_5147_1_219 ec87256_5147_1_194

@[reducible] noncomputable def ec87256_5147_1_231 :
    Nat :=
  Nat.add ec87256_5147_1_173 ec87256_5147_1_222

@[reducible] noncomputable def ec87256_5147_1_232 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_81 (ec87256_5147_1_83 p) (ec87256_5147_1_226 p)

@[reducible] noncomputable def ec87256_5147_1_233 :
    Nat :=
  Nat.add ec87256_5147_1_189 ec87256_5147_1_225

@[reducible] noncomputable def ec87256_5147_1_234 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_84 ec87256_5147_1_93 (ec87256_5147_1_232 p)

@[reducible] noncomputable def ec87256_5147_1_235 :
    Nat :=
  Nat.add ec87256_5147_1_206 ec87256_5147_1_224

@[reducible] noncomputable def ec87256_5147_1_236 :
    Nat :=
  Nat.add ec87256_5147_1_175 ec87256_5147_1_228

@[reducible] noncomputable def ec87256_5147_1_237 :
    Nat :=
  Nat.add ec87256_5147_1_191 ec87256_5147_1_227

@[reducible] noncomputable def ec87256_5147_1_238 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_85 (ec87256_5147_1_68 p) (ec87256_5147_1_234 p)

@[reducible] noncomputable def ec87256_5147_1_239 :
    Nat :=
  Nat.add ec87256_5147_1_204 ec87256_5147_1_229

@[reducible] noncomputable def ec87256_5147_1_240 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_88 (ec87256_5147_1_82 p) (ec87256_5147_1_238 p)

@[reducible] noncomputable def ec87256_5147_1_241 :
    Nat :=
  Nat.add ec87256_5147_1_217 ec87256_5147_1_230

@[reducible] noncomputable def ec87256_5147_1_242 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_89 (ec87256_5147_1_67 p) (ec87256_5147_1_240 p)

@[reducible] noncomputable def ec87256_5147_1_243 :
    Nat :=
  Nat.add ec87256_5147_1_220 ec87256_5147_1_236

@[reducible] noncomputable def ec87256_5147_1_244 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_90 (ec87256_5147_1_65 p) (ec87256_5147_1_242 p)

@[reducible] noncomputable def ec87256_5147_1_245 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_92 (ec87256_5147_1_13 p) (ec87256_5147_1_244 p)

@[reducible] noncomputable def ec87256_5147_1_246 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_94 (ec87256_5147_1_64 p) (ec87256_5147_1_245 p)

@[reducible] noncomputable def ec87256_5147_1_247 :
    Nat :=
  Nat.add ec87256_5147_1_233 ec87256_5147_1_231

@[reducible] noncomputable def ec87256_5147_1_248 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_95 (ec87256_5147_1_17 p) (ec87256_5147_1_246 p)

@[reducible] noncomputable def ec87256_5147_1_249 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3171209381287236215575204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3171209381287236215575204) ec87256_5147_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3171209381287236215575204) ec87256_5147_1_96 (ec87256_5147_1_77 p) (ec87256_5147_1_248 p)

@[reducible] noncomputable def ec87256_5147_1_253 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3171209381287236215575204) ec87256_5147_1_98 (ec87256_5147_1_249 p)

@[reducible] noncomputable def ec87256_5147_1_264 :
    Nat :=
  Nat.add ec87256_5147_1_239 ec87256_5147_1_235

@[reducible] noncomputable def ec87256_5147_1_265 :
    Nat :=
  Nat.add ec87256_5147_1_237 ec87256_5147_1_241

@[reducible] noncomputable def ec87256_5147_1_266 :
    Nat :=
  Nat.add ec87256_5147_1_243 ec87256_5147_1_264

@[reducible] noncomputable def ec87256_5147_1_267 :
    Nat :=
  Nat.add ec87256_5147_1_247 ec87256_5147_1_265

end OAI.NumberTheory.ABC.Effective.Assembly
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_BoxScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC.Transport

@[reducible] noncomputable def ec42542_1180_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 512) (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1180_1_2

@[reducible] noncomputable def ec42542_1180_1_12 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec42542_1180_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) ec42542_1180_1_1

@[reducible] noncomputable def ec42542_1180_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_5

@[reducible] noncomputable def ec42542_1180_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_15

@[reducible] noncomputable def ec42542_1180_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1180_1_7

@[reducible] noncomputable def ec42542_1180_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_15

@[reducible] noncomputable def ec42542_1180_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_11

@[reducible] noncomputable def ec42542_1180_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_11

@[reducible] noncomputable def ec42542_1180_1_24 :
    Nat :=
  ec42542_1180_1_20 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_25 :
    Nat :=
  ec42542_1180_1_18 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_26 :
    Nat :=
  ec42542_1180_1_21 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_27 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_12 p)

@[reducible] noncomputable def ec42542_1180_1_28 :
    Nat :=
  ec42542_1180_1_23 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_17

@[reducible] noncomputable def ec42542_1180_1_31 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1180_1_24

@[reducible] noncomputable def ec42542_1180_1_32 :
    Nat :=
  ec42542_1180_1_23 ec42542_1180_1_2

@[reducible] noncomputable def ec42542_1180_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_29

@[reducible] noncomputable def ec42542_1180_1_34 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec42542_1180_1_26

@[reducible] noncomputable def ec42542_1180_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) (nat_lit 1) ec42542_1180_1_7 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 463184))

@[reducible] noncomputable def ec42542_1180_1_36 :
    Nat :=
  ec42542_1180_1_20 ec42542_1180_1_1

@[reducible] noncomputable def ec42542_1180_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1180_1_28

@[reducible] noncomputable def ec42542_1180_1_38 :
    Nat :=
  Nat.mul (nat_lit 512) ec42542_1180_1_36

@[reducible] noncomputable def ec42542_1180_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec42542_1180_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec42542_1180_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_33

@[reducible] noncomputable def ec42542_1180_1_42 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec42542_1180_1_37

@[reducible] noncomputable def ec42542_1180_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_40

@[reducible] noncomputable def ec42542_1180_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_43

@[reducible] noncomputable def ec42542_1180_1_46 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_41 (ec42542_1180_1_12 p)

@[reducible] noncomputable def ec42542_1180_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_44

@[reducible] noncomputable def ec42542_1180_1_49 :
    Nat :=
  Nat.add ec42542_1180_1_34 ec42542_1180_1_32

@[reducible] noncomputable def ec42542_1180_1_50 :
    Nat :=
  Nat.add ec42542_1180_1_25 ec42542_1180_1_38

@[reducible] noncomputable def ec42542_1180_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_47

@[reducible] noncomputable def ec42542_1180_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_5 ec42542_1180_1_22 ec42542_1180_1_35

@[reducible] noncomputable def ec42542_1180_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_52

@[reducible] noncomputable def ec42542_1180_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec42542_1180_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_46 p ec42542_1180_1_13

@[reducible] noncomputable def ec42542_1180_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1180_1_46 p ec42542_1180_1_14

@[reducible] noncomputable def ec42542_1180_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_54

@[reducible] noncomputable def ec42542_1180_1_59 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_56 p)

@[reducible] noncomputable def ec42542_1180_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_57 p)

@[reducible] noncomputable def ec42542_1180_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_58

@[reducible] noncomputable def ec42542_1180_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1180_1_61

@[reducible] noncomputable def ec42542_1180_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1180_1_61

@[reducible] noncomputable def ec42542_1180_1_64 :
    Nat :=
  ec42542_1180_1_62 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_65 :
    Nat :=
  ec42542_1180_1_63 (nat_lit 1)

@[reducible] noncomputable def ec42542_1180_1_66 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1180_1_64

@[reducible] noncomputable def ec42542_1180_1_67 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_5

@[reducible] noncomputable def ec42542_1180_1_68 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_5

@[reducible] noncomputable def ec42542_1180_1_70 :
    Nat :=
  Nat.mul (nat_lit 9) ec42542_1180_1_65

@[reducible] noncomputable def ec42542_1180_1_71 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_17

@[reducible] noncomputable def ec42542_1180_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_17 ec42542_1180_1_8 ec42542_1180_1_53

@[reducible] noncomputable def ec42542_1180_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1180_1_67

@[reducible] noncomputable def ec42542_1180_1_74 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_17

@[reducible] noncomputable def ec42542_1180_1_75 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_29

@[reducible] noncomputable def ec42542_1180_1_76 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_29

@[reducible] noncomputable def ec42542_1180_1_77 :
    Nat :=
  ec42542_1180_1_4 ec42542_1180_1_73

@[reducible] noncomputable def ec42542_1180_1_78 :
    Nat :=
  Nat.mul (nat_lit 256) ec42542_1180_1_76

@[reducible] noncomputable def ec42542_1180_1_79 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1180_1_75

@[reducible] noncomputable def ec42542_1180_1_80 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_33

@[reducible] noncomputable def ec42542_1180_1_81 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_33

@[reducible] noncomputable def ec42542_1180_1_83 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_40

@[reducible] noncomputable def ec42542_1180_1_84 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_40

@[reducible] noncomputable def ec42542_1180_1_85 :
    Nat :=
  Nat.mul (nat_lit 594) ec42542_1180_1_80

@[reducible] noncomputable def ec42542_1180_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec42542_1180_1_82

@[reducible] noncomputable def ec42542_1180_1_87 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_43

@[reducible] noncomputable def ec42542_1180_1_88 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_43

@[reducible] noncomputable def ec42542_1180_1_89 :
    Nat :=
  Nat.mul (nat_lit 214) ec42542_1180_1_88

@[reducible] noncomputable def ec42542_1180_1_90 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_44

@[reducible] noncomputable def ec42542_1180_1_91 :
    Nat :=
  Nat.mul (nat_lit 196) ec42542_1180_1_87

@[reducible] noncomputable def ec42542_1180_1_92 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_44

@[reducible] noncomputable def ec42542_1180_1_93 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_47

@[reducible] noncomputable def ec42542_1180_1_94 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_47

@[reducible] noncomputable def ec42542_1180_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_29 ec42542_1180_1_9 ec42542_1180_1_72

@[reducible] noncomputable def ec42542_1180_1_96 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_52

@[reducible] noncomputable def ec42542_1180_1_97 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_52

@[reducible] noncomputable def ec42542_1180_1_99 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_54

@[reducible] noncomputable def ec42542_1180_1_100 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_54

@[reducible] noncomputable def ec42542_1180_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec42542_1180_1_51 (ec42542_1180_1_57 p)

@[reducible] noncomputable def ec42542_1180_1_102 :
    Nat :=
  ec42542_1180_1_62 ec42542_1180_1_58

@[reducible] noncomputable def ec42542_1180_1_103 :
    Nat :=
  ec42542_1180_1_63 ec42542_1180_1_58

@[reducible] noncomputable def ec42542_1180_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec42542_1180_1_101 p)

@[reducible] noncomputable def ec42542_1180_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1180_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec42542_1180_1_2 ec42542_1180_1_82 ec42542_1180_1_39

@[reducible] noncomputable def ec42542_1180_1_106 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) (nat_lit 1) (ec42542_1180_1_101 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052))

@[reducible] noncomputable def ec42542_1180_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1180_1_11 ec42542_1180_1_105

@[reducible] noncomputable def ec42542_1180_1_111 :
    Nat :=
  Nat.add ec42542_1180_1_66 ec42542_1180_1_74

@[reducible] noncomputable def ec42542_1180_1_112 :
    Nat :=
  Nat.add ec42542_1180_1_80 ec42542_1180_1_65

@[reducible] noncomputable def ec42542_1180_1_113 :
    Nat :=
  Nat.add ec42542_1180_1_68 ec42542_1180_1_81

@[reducible] noncomputable def ec42542_1180_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10943)) ec42542_1180_1_112

@[reducible] noncomputable def ec42542_1180_1_115 :
    Nat :=
  Nat.add ec42542_1180_1_79 ec42542_1180_1_71

@[reducible] noncomputable def ec42542_1180_1_116 :
    Nat :=
  ec42542_1180_1_4 ec42542_1180_1_113

@[reducible] noncomputable def ec42542_1180_1_117 :
    Nat :=
  ec42542_1180_1_3 ec42542_1180_1_115

@[reducible] noncomputable def ec42542_1180_1_118 :
    Nat :=
  Nat.add ec42542_1180_1_85 ec42542_1180_1_78

@[reducible] noncomputable def ec42542_1180_1_119 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec42542_1180_1_118

@[reducible] noncomputable def ec42542_1180_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_33 ec42542_1180_1_55 ec42542_1180_1_95

@[reducible] noncomputable def ec42542_1180_1_121 :
    Nat :=
  Nat.add ec42542_1180_1_89 ec42542_1180_1_83

@[reducible] noncomputable def ec42542_1180_1_122 :
    Nat :=
  Nat.add ec42542_1180_1_102 ec42542_1180_1_70

@[reducible] noncomputable def ec42542_1180_1_123 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) ec42542_1180_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) ec42542_1180_1_1 (ec42542_1180_1_57 p) (ec42542_1180_1_106 p)

@[reducible] noncomputable def ec42542_1180_1_124 :
    Nat :=
  ec42542_1180_1_0 ec42542_1180_1_121

@[reducible] noncomputable def ec42542_1180_1_125 :
    Nat :=
  ec42542_1180_1_0 ec42542_1180_1_122

@[reducible] noncomputable def ec42542_1180_1_126 :
    Nat :=
  Nat.add ec42542_1180_1_90 ec42542_1180_1_91

@[reducible] noncomputable def ec42542_1180_1_127 :
    Nat :=
  Nat.add ec42542_1180_1_84 ec42542_1180_1_96

@[reducible] noncomputable def ec42542_1180_1_128 :
    Nat :=
  Nat.add ec42542_1180_1_94 ec42542_1180_1_87

@[reducible] noncomputable def ec42542_1180_1_129 :
    Nat :=
  ec42542_1180_1_3 ec42542_1180_1_128

@[reducible] noncomputable def ec42542_1180_1_130 :
    Nat :=
  ec42542_1180_1_0 ec42542_1180_1_126

@[reducible] noncomputable def ec42542_1180_1_131 :
    Nat :=
  ec42542_1180_1_0 ec42542_1180_1_127

@[reducible] noncomputable def ec42542_1180_1_135 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec42542_1180_1_15 (ec42542_1180_1_123 p)

@[reducible] noncomputable def ec42542_1180_1_136 :
    Nat :=
  Nat.add ec42542_1180_1_92 ec42542_1180_1_103

@[reducible] noncomputable def ec42542_1180_1_137 :
    Nat :=
  Nat.add ec42542_1180_1_99 ec42542_1180_1_93

@[reducible] noncomputable def ec42542_1180_1_138 :
    Nat :=
  ec42542_1180_1_3 ec42542_1180_1_137

@[reducible] noncomputable def ec42542_1180_1_139 :
    Nat :=
  Nat.add ec42542_1180_1_77 ec42542_1180_1_116

@[reducible] noncomputable def ec42542_1180_1_140 :
    Nat :=
  Nat.add ec42542_1180_1_111 ec42542_1180_1_100

@[reducible] noncomputable def ec42542_1180_1_141 :
    Nat :=
  ec42542_1180_1_3 ec42542_1180_1_140

@[reducible] noncomputable def ec42542_1180_1_142 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_40 (ec42542_1180_1_59 p) ec42542_1180_1_120

@[reducible] noncomputable def ec42542_1180_1_143 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_43) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_43 (ec42542_1180_1_27 p) (ec42542_1180_1_142 p)

@[reducible] noncomputable def ec42542_1180_1_144 :
    Nat :=
  Nat.add ec42542_1180_1_97 ec42542_1180_1_136

@[reducible] noncomputable def ec42542_1180_1_145 :
    Nat :=
  ec42542_1180_1_0 ec42542_1180_1_144

@[reducible] noncomputable def ec42542_1180_1_146 :
    Nat :=
  Nat.add ec42542_1180_1_117 ec42542_1180_1_119

@[reducible] noncomputable def ec42542_1180_1_147 :
    Nat :=
  Nat.add ec42542_1180_1_125 ec42542_1180_1_114

@[reducible] noncomputable def ec42542_1180_1_149 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_44 (ec42542_1180_1_60 p) (ec42542_1180_1_143 p)

@[reducible] noncomputable def ec42542_1180_1_150 :
    Nat :=
  Nat.add ec42542_1180_1_130 ec42542_1180_1_138

@[reducible] noncomputable def ec42542_1180_1_151 :
    Nat :=
  Nat.add ec42542_1180_1_131 ec42542_1180_1_139

@[reducible] noncomputable def ec42542_1180_1_152 :
    Nat :=
  Nat.add ec42542_1180_1_129 ec42542_1180_1_145

@[reducible] noncomputable def ec42542_1180_1_153 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_47 ec42542_1180_1_86 (ec42542_1180_1_149 p)

@[reducible] noncomputable def ec42542_1180_1_155 :
    Nat :=
  Nat.add ec42542_1180_1_141 ec42542_1180_1_147

@[reducible] noncomputable def ec42542_1180_1_156 :
    Nat :=
  Nat.add ec42542_1180_1_124 ec42542_1180_1_150

@[reducible] noncomputable def ec42542_1180_1_157 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_52 (ec42542_1180_1_104 p) (ec42542_1180_1_153 p)

@[reducible] noncomputable def ec42542_1180_1_158 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_54 ec42542_1180_1_6 (ec42542_1180_1_157 p)

@[reducible] noncomputable def ec42542_1180_1_159 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 463184) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 463184) ec42542_1180_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 463184) ec42542_1180_1_58 ec42542_1180_1_10 (ec42542_1180_1_158 p)

@[reducible] noncomputable def ec42542_1180_1_160 :
    Nat :=
  Nat.add ec42542_1180_1_146 ec42542_1180_1_152

@[reducible] noncomputable def ec42542_1180_1_163 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 463184) ec42542_1180_1_61 (ec42542_1180_1_159 p)

@[reducible] noncomputable def ec42542_1180_1_174 :
    Nat :=
  Nat.add ec42542_1180_1_151 ec42542_1180_1_156

@[reducible] noncomputable def ec42542_1180_1_175 :
    Nat :=
  Nat.add ec42542_1180_1_155 ec42542_1180_1_160

@[reducible] noncomputable def ec42542_1362_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_5 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec42542_1362_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec42542_1362_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_18 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec42542_1362_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_1 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec42542_1362_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec42542_1362_1_0

@[reducible] noncomputable def ec42542_1362_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_6

@[reducible] noncomputable def ec42542_1362_1_26 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_1 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec42542_1362_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1362_1_3

@[reducible] noncomputable def ec42542_1362_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_22

@[reducible] noncomputable def ec42542_1362_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec42542_1362_1_14

@[reducible] noncomputable def ec42542_1362_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_28

@[reducible] noncomputable def ec42542_1362_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1362_1_14

@[reducible] noncomputable def ec42542_1362_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_28

@[reducible] noncomputable def ec42542_1362_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_22

@[reducible] noncomputable def ec42542_1362_1_37 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_26 p)

@[reducible] noncomputable def ec42542_1362_1_38 :
    Nat :=
  ec42542_1362_1_36 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_41 :
    Nat :=
  ec42542_1362_1_30 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_42 :
    Nat :=
  ec42542_1362_1_35 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_25

@[reducible] noncomputable def ec42542_1362_1_45 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_20 p)

@[reducible] noncomputable def ec42542_1362_1_46 :
    Nat :=
  ec42542_1362_1_33 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_48 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec42542_1362_1_20 p)

@[reducible] noncomputable def ec42542_1362_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec42542_1362_1_31

@[reducible] noncomputable def ec42542_1362_1_50 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec42542_1362_1_42

@[reducible] noncomputable def ec42542_1362_1_51 :
    Nat :=
  ec42542_1362_1_36 ec42542_1362_1_0

@[reducible] noncomputable def ec42542_1362_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_44

@[reducible] noncomputable def ec42542_1362_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1362_1_46

@[reducible] noncomputable def ec42542_1362_1_54 :
    Nat :=
  ec42542_1362_1_33 ec42542_1362_1_3

@[reducible] noncomputable def ec42542_1362_1_55 :
    Nat :=
  ec42542_1362_1_30 ec42542_1362_1_0

@[reducible] noncomputable def ec42542_1362_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_48 p)

@[reducible] noncomputable def ec42542_1362_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52853489688039954705749972))

@[reducible] noncomputable def ec42542_1362_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1362_1_55

@[reducible] noncomputable def ec42542_1362_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec42542_1362_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec42542_1362_1_60 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1362_1_51

@[reducible] noncomputable def ec42542_1362_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_52

@[reducible] noncomputable def ec42542_1362_1_63 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec42542_1362_1_53

@[reducible] noncomputable def ec42542_1362_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_61

@[reducible] noncomputable def ec42542_1362_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec42542_1362_1_58

@[reducible] noncomputable def ec42542_1362_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_65

@[reducible] noncomputable def ec42542_1362_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_67

@[reducible] noncomputable def ec42542_1362_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_62 (ec42542_1362_1_26 p)

@[reducible] noncomputable def ec42542_1362_1_72 :
    Nat :=
  Nat.add ec42542_1362_1_50 ec42542_1362_1_54

@[reducible] noncomputable def ec42542_1362_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_69

@[reducible] noncomputable def ec42542_1362_1_74 :
    Nat :=
  Nat.add ec42542_1362_1_60 ec42542_1362_1_41

@[reducible] noncomputable def ec42542_1362_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_62 (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1362_1_27

@[reducible] noncomputable def ec42542_1362_1_76 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec42542_1362_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec42542_1362_1_76

@[reducible] noncomputable def ec42542_1362_1_78 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_75 p)

@[reducible] noncomputable def ec42542_1362_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_73

@[reducible] noncomputable def ec42542_1362_1_80 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_70 p ec42542_1362_1_29

@[reducible] noncomputable def ec42542_1362_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_70 p ec42542_1362_1_21

@[reducible] noncomputable def ec42542_1362_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_62 (ec42542_1362_1_20 p) ec42542_1362_1_23

@[reducible] noncomputable def ec42542_1362_1_83 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec42542_1362_1_82 p)

@[reducible] noncomputable def ec42542_1362_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_79

@[reducible] noncomputable def ec42542_1362_1_86 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec42542_1362_1_80 p)

@[reducible] noncomputable def ec42542_1362_1_90 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_80 p)

@[reducible] noncomputable def ec42542_1362_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_81 p)

@[reducible] noncomputable def ec42542_1362_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_82 p)

@[reducible] noncomputable def ec42542_1362_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_86 p)

@[reducible] noncomputable def ec42542_1362_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_83 p)

@[reducible] noncomputable def ec42542_1362_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_85

@[reducible] noncomputable def ec42542_1362_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_95

@[reducible] noncomputable def ec42542_1362_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_43 ec42542_1362_1_71 (OAI.NumberTheory.ABC.Effective.Params.H p)

@[reducible] noncomputable def ec42542_1362_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_97

@[reducible] noncomputable def ec42542_1362_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_99 p)

@[reducible] noncomputable def ec42542_1362_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_101

@[reducible] noncomputable def ec42542_1362_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_103

@[reducible] noncomputable def ec42542_1362_1_105 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec42542_1362_1_99 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec42542_1362_1_106 :
    Nat :=
  Nat.add ec42542_1362_1_66 ec42542_1362_1_74

@[reducible] noncomputable def ec42542_1362_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_104

@[reducible] noncomputable def ec42542_1362_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_107

@[reducible] noncomputable def ec42542_1362_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_6 ec42542_1362_1_77 ec42542_1362_1_57

@[reducible] noncomputable def ec42542_1362_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec42542_1362_1_108

@[reducible] noncomputable def ec42542_1362_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_109

@[reducible] noncomputable def ec42542_1362_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec42542_1362_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec42542_1362_1_0 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec42542_1362_1_105 p)

@[reducible] noncomputable def ec42542_1362_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_113

@[reducible] noncomputable def ec42542_1362_1_117 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec42542_1362_1_99 p) (ec42542_1362_1_20 p)

@[reducible] noncomputable def ec42542_1362_1_118 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_43 (ec42542_1362_1_99 p) (ec42542_1362_1_48 p)

@[reducible] noncomputable def ec42542_1362_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_116

@[reducible] noncomputable def ec42542_1362_1_120 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_118 p)

@[reducible] noncomputable def ec42542_1362_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_119

@[reducible] noncomputable def ec42542_1362_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_121

@[reducible] noncomputable def ec42542_1362_1_126 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec42542_1362_1_22 (ec42542_1362_1_114 p)

@[reducible] noncomputable def ec42542_1362_1_128 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1362_1_43 ec42542_1362_1_76 (ec42542_1362_1_81 p)

@[reducible] noncomputable def ec42542_1362_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_123

@[reducible] noncomputable def ec42542_1362_1_131 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1362_1_128 p)

@[reducible] noncomputable def ec42542_1362_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_130

@[reducible] noncomputable def ec42542_1362_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1362_1_132

@[reducible] noncomputable def ec42542_1362_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1362_1_132

@[reducible] noncomputable def ec42542_1362_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1362_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec42542_1362_1_3 ec42542_1362_1_108 ec42542_1362_1_59

@[reducible] noncomputable def ec42542_1362_1_136 :
    Nat :=
  ec42542_1362_1_134 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_137 :
    Nat :=
  ec42542_1362_1_133 (nat_lit 1)

@[reducible] noncomputable def ec42542_1362_1_138 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec42542_1362_1_137

@[reducible] noncomputable def ec42542_1362_1_139 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_6

@[reducible] noncomputable def ec42542_1362_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1362_1_137

@[reducible] noncomputable def ec42542_1362_1_141 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_6

@[reducible] noncomputable def ec42542_1362_1_142 :
    Nat :=
  Nat.mul (nat_lit 69) ec42542_1362_1_136

@[reducible] noncomputable def ec42542_1362_1_143 :
    Nat :=
  Nat.mul (nat_lit 100) ec42542_1362_1_139

@[reducible] noncomputable def ec42542_1362_1_144 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_25

@[reducible] noncomputable def ec42542_1362_1_145 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_25

@[reducible] noncomputable def ec42542_1362_1_146 :
    Nat :=
  Nat.mul (nat_lit 594) ec42542_1362_1_141

@[reducible] noncomputable def ec42542_1362_1_147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3769701385614618056637792)) ec42542_1362_1_140

@[reducible] noncomputable def ec42542_1362_1_151 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_44

@[reducible] noncomputable def ec42542_1362_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1362_1_28 ec42542_1362_1_135

@[reducible] noncomputable def ec42542_1362_1_154 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_44

@[reducible] noncomputable def ec42542_1362_1_155 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_52

@[reducible] noncomputable def ec42542_1362_1_156 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_52

@[reducible] noncomputable def ec42542_1362_1_157 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_61

@[reducible] noncomputable def ec42542_1362_1_158 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_61

@[reducible] noncomputable def ec42542_1362_1_159 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_65

@[reducible] noncomputable def ec42542_1362_1_160 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_65

@[reducible] noncomputable def ec42542_1362_1_161 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_67

@[reducible] noncomputable def ec42542_1362_1_162 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_67

@[reducible] noncomputable def ec42542_1362_1_163 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_69

@[reducible] noncomputable def ec42542_1362_1_164 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_69

@[reducible] noncomputable def ec42542_1362_1_165 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_73

@[reducible] noncomputable def ec42542_1362_1_166 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_73

@[reducible] noncomputable def ec42542_1362_1_167 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_79

@[reducible] noncomputable def ec42542_1362_1_168 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_79

@[reducible] noncomputable def ec42542_1362_1_169 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_85

@[reducible] noncomputable def ec42542_1362_1_170 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_85

@[reducible] noncomputable def ec42542_1362_1_171 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_95

@[reducible] noncomputable def ec42542_1362_1_172 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_95

@[reducible] noncomputable def ec42542_1362_1_173 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_97

@[reducible] noncomputable def ec42542_1362_1_174 :
    Nat :=
  Nat.mul (nat_lit 1000) ec42542_1362_1_171

@[reducible] noncomputable def ec42542_1362_1_175 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_97

@[reducible] noncomputable def ec42542_1362_1_176 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_101

@[reducible] noncomputable def ec42542_1362_1_178 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_101

@[reducible] noncomputable def ec42542_1362_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_25 ec42542_1362_1_112 ec42542_1362_1_110

@[reducible] noncomputable def ec42542_1362_1_180 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_103

@[reducible] noncomputable def ec42542_1362_1_181 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_103

@[reducible] noncomputable def ec42542_1362_1_182 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_104

@[reducible] noncomputable def ec42542_1362_1_183 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_104

@[reducible] noncomputable def ec42542_1362_1_184 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_107

@[reducible] noncomputable def ec42542_1362_1_185 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_107

@[reducible] noncomputable def ec42542_1362_1_186 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_109

@[reducible] noncomputable def ec42542_1362_1_187 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_109

@[reducible] noncomputable def ec42542_1362_1_188 :
    Nat :=
  Nat.mul (nat_lit 65536) ec42542_1362_1_184

@[reducible] noncomputable def ec42542_1362_1_189 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_113

@[reducible] noncomputable def ec42542_1362_1_190 :
    Nat :=
  Nat.mul (nat_lit 300) ec42542_1362_1_187

@[reducible] noncomputable def ec42542_1362_1_191 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_113

@[reducible] noncomputable def ec42542_1362_1_192 :
    Nat :=
  Nat.mul (nat_lit 214) ec42542_1362_1_186

@[reducible] noncomputable def ec42542_1362_1_193 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_116

@[reducible] noncomputable def ec42542_1362_1_194 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_116

@[reducible] noncomputable def ec42542_1362_1_195 :
    Nat :=
  Nat.mul (nat_lit 65536) ec42542_1362_1_189

@[reducible] noncomputable def ec42542_1362_1_196 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_44) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_44 (ec42542_1362_1_5 B) ec42542_1362_1_179

@[reducible] noncomputable def ec42542_1362_1_197 :
    Nat :=
  Nat.mul (nat_lit 10000) ec42542_1362_1_194

@[reducible] noncomputable def ec42542_1362_1_198 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_119

@[reducible] noncomputable def ec42542_1362_1_199 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_119

@[reducible] noncomputable def ec42542_1362_1_200 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_121

@[reducible] noncomputable def ec42542_1362_1_201 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_121

@[reducible] noncomputable def ec42542_1362_1_202 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_123

@[reducible] noncomputable def ec42542_1362_1_203 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_123

@[reducible] noncomputable def ec42542_1362_1_204 :
    Nat :=
  Nat.mul (nat_lit 1) ec42542_1362_1_202

@[reducible] noncomputable def ec42542_1362_1_205 :
    Nat :=
  ec42542_1362_1_133 ec42542_1362_1_130

@[reducible] noncomputable def ec42542_1362_1_206 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1362_1_202

@[reducible] noncomputable def ec42542_1362_1_207 :
    Nat :=
  ec42542_1362_1_134 ec42542_1362_1_130

@[reducible] noncomputable def ec42542_1362_1_208 :
    Nat :=
  Nat.mul (nat_lit 256) ec42542_1362_1_205

@[reducible] noncomputable def ec42542_1362_1_209 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1362_1_207

@[reducible] noncomputable def ec42542_1362_1_210 :
    Nat :=
  Nat.add ec42542_1362_1_142 ec42542_1362_1_143

@[reducible] noncomputable def ec42542_1362_1_211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 54760833023916440690796)) ec42542_1362_1_210

@[reducible] noncomputable def ec42542_1362_1_213 :
    Nat :=
  Nat.add ec42542_1362_1_158 ec42542_1362_1_144

@[reducible] noncomputable def ec42542_1362_1_214 :
    Nat :=
  Nat.add ec42542_1362_1_154 ec42542_1362_1_156

@[reducible] noncomputable def ec42542_1362_1_215 :
    Nat :=
  ec42542_1362_1_7 ec42542_1362_1_213

@[reducible] noncomputable def ec42542_1362_1_216 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_214

@[reducible] noncomputable def ec42542_1362_1_217 :
    Nat :=
  Nat.add ec42542_1362_1_163 ec42542_1362_1_138

@[reducible] noncomputable def ec42542_1362_1_218 :
    Nat :=
  Nat.add ec42542_1362_1_168 ec42542_1362_1_138

@[reducible] noncomputable def ec42542_1362_1_221 :
    Nat :=
  Nat.add ec42542_1362_1_164 ec42542_1362_1_161

@[reducible] noncomputable def ec42542_1362_1_222 :
    Nat :=
  ec42542_1362_1_10 ec42542_1362_1_221

@[reducible] noncomputable def ec42542_1362_1_223 :
    Nat :=
  Nat.add ec42542_1362_1_176 ec42542_1362_1_151

@[reducible] noncomputable def ec42542_1362_1_224 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_223

@[reducible] noncomputable def ec42542_1362_1_225 :
    Nat :=
  Nat.add ec42542_1362_1_167 ec42542_1362_1_166

@[reducible] noncomputable def ec42542_1362_1_226 :
    Nat :=
  Nat.add ec42542_1362_1_145 ec42542_1362_1_186

@[reducible] noncomputable def ec42542_1362_1_227 :
    Nat :=
  ec42542_1362_1_2 ec42542_1362_1_225

@[reducible] noncomputable def ec42542_1362_1_228 :
    Nat :=
  Nat.add ec42542_1362_1_165 ec42542_1362_1_172

@[reducible] noncomputable def ec42542_1362_1_229 :
    Nat :=
  ec42542_1362_1_7 ec42542_1362_1_226

@[reducible] noncomputable def ec42542_1362_1_230 :
    Nat :=
  ec42542_1362_1_2 ec42542_1362_1_228

@[reducible] noncomputable def ec42542_1362_1_231 :
    Nat :=
  Nat.add ec42542_1362_1_170 ec42542_1362_1_173

@[reducible] noncomputable def ec42542_1362_1_232 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_52 (ec42542_1362_1_131 p) (ec42542_1362_1_196 B)

@[reducible] noncomputable def ec42542_1362_1_233 :
    Nat :=
  Nat.add ec42542_1362_1_141 ec42542_1362_1_203

@[reducible] noncomputable def ec42542_1362_1_234 :
    Nat :=
  Nat.add ec42542_1362_1_174 ec42542_1362_1_169

@[reducible] noncomputable def ec42542_1362_1_235 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_234

@[reducible] noncomputable def ec42542_1362_1_236 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1649267441661483390207999)) ec42542_1362_1_233

@[reducible] noncomputable def ec42542_1362_1_237 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_231

@[reducible] noncomputable def ec42542_1362_1_238 :
    Nat :=
  Nat.add ec42542_1362_1_162 ec42542_1362_1_193

@[reducible] noncomputable def ec42542_1362_1_239 :
    Nat :=
  Nat.add ec42542_1362_1_146 ec42542_1362_1_208

@[reducible] noncomputable def ec42542_1362_1_240 :
    Nat :=
  ec42542_1362_1_10 ec42542_1362_1_238

@[reducible] noncomputable def ec42542_1362_1_241 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6442450943990169493049)) ec42542_1362_1_239

@[reducible] noncomputable def ec42542_1362_1_242 :
    Nat :=
  Nat.add ec42542_1362_1_206 ec42542_1362_1_159

@[reducible] noncomputable def ec42542_1362_1_244 :
    Nat :=
  Nat.add ec42542_1362_1_209 ec42542_1362_1_160

@[reducible] noncomputable def ec42542_1362_1_245 :
    Nat :=
  Nat.add ec42542_1362_1_181 ec42542_1362_1_182

@[reducible] noncomputable def ec42542_1362_1_246 :
    Nat :=
  ec42542_1362_1_7 ec42542_1362_1_244

@[reducible] noncomputable def ec42542_1362_1_247 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_61 ec42542_1362_1_13 (ec42542_1362_1_232 p B)

@[reducible] noncomputable def ec42542_1362_1_248 :
    Nat :=
  Nat.add ec42542_1362_1_147 ec42542_1362_1_211

@[reducible] noncomputable def ec42542_1362_1_249 :
    Nat :=
  Nat.add ec42542_1362_1_175 ec42542_1362_1_200

@[reducible] noncomputable def ec42542_1362_1_250 :
    Nat :=
  Nat.add ec42542_1362_1_193 ec42542_1362_1_183

@[reducible] noncomputable def ec42542_1362_1_251 :
    Nat :=
  Nat.add ec42542_1362_1_190 ec42542_1362_1_185

@[reducible] noncomputable def ec42542_1362_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 549755813887161139199)) ec42542_1362_1_251

@[reducible] noncomputable def ec42542_1362_1_253 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_250

@[reducible] noncomputable def ec42542_1362_1_254 :
    Nat :=
  Nat.add ec42542_1362_1_197 ec42542_1362_1_191

@[reducible] noncomputable def ec42542_1362_1_255 :
    Nat :=
  Nat.add ec42542_1362_1_198 ec42542_1362_1_192

@[reducible] noncomputable def ec42542_1362_1_256 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_255

@[reducible] noncomputable def ec42542_1362_1_257 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799999)) ec42542_1362_1_254

@[reducible] noncomputable def ec42542_1362_1_258 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_65 ec42542_1362_1_16 (ec42542_1362_1_247 p B)

@[reducible] noncomputable def ec42542_1362_1_259 :
    Nat :=
  Nat.add ec42542_1362_1_199 ec42542_1362_1_203

@[reducible] noncomputable def ec42542_1362_1_260 :
    Nat :=
  Nat.add ec42542_1362_1_204 ec42542_1362_1_207

@[reducible] noncomputable def ec42542_1362_1_262 :
    Nat :=
  Nat.add ec42542_1362_1_188 ec42542_1362_1_217

@[reducible] noncomputable def ec42542_1362_1_263 :
    Nat :=
  ec42542_1362_1_10 ec42542_1362_1_262

@[reducible] noncomputable def ec42542_1362_1_264 :
    Nat :=
  Nat.add ec42542_1362_1_195 ec42542_1362_1_218

@[reducible] noncomputable def ec42542_1362_1_265 :
    Nat :=
  ec42542_1362_1_2 ec42542_1362_1_264

@[reducible] noncomputable def ec42542_1362_1_266 :
    Nat :=
  Nat.add ec42542_1362_1_242 ec42542_1362_1_157

@[reducible] noncomputable def ec42542_1362_1_267 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_67 (ec42542_1362_1_93 p) (ec42542_1362_1_258 p B)

@[reducible] noncomputable def ec42542_1362_1_268 :
    Nat :=
  ec42542_1362_1_7 ec42542_1362_1_266

@[reducible] noncomputable def ec42542_1362_1_269 :
    Nat :=
  Nat.add ec42542_1362_1_245 ec42542_1362_1_178

@[reducible] noncomputable def ec42542_1362_1_270 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_269

@[reducible] noncomputable def ec42542_1362_1_271 :
    Nat :=
  Nat.add ec42542_1362_1_155 ec42542_1362_1_259

@[reducible] noncomputable def ec42542_1362_1_272 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_271

@[reducible] noncomputable def ec42542_1362_1_273 :
    Nat :=
  Nat.add ec42542_1362_1_249 ec42542_1362_1_180

@[reducible] noncomputable def ec42542_1362_1_274 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_273

@[reducible] noncomputable def ec42542_1362_1_275 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_69 (ec42542_1362_1_80 p) (ec42542_1362_1_267 p B)

@[reducible] noncomputable def ec42542_1362_1_276 :
    Nat :=
  Nat.add ec42542_1362_1_222 ec42542_1362_1_227

@[reducible] noncomputable def ec42542_1362_1_277 :
    Nat :=
  Nat.add ec42542_1362_1_216 ec42542_1362_1_248

@[reducible] noncomputable def ec42542_1362_1_278 :
    Nat :=
  Nat.add ec42542_1362_1_260 ec42542_1362_1_201

@[reducible] noncomputable def ec42542_1362_1_279 :
    Nat :=
  ec42542_1362_1_9 ec42542_1362_1_278

@[reducible] noncomputable def ec42542_1362_1_280 :
    Nat :=
  Nat.add ec42542_1362_1_229 ec42542_1362_1_240

@[reducible] noncomputable def ec42542_1362_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_73 (ec42542_1362_1_94 p) (ec42542_1362_1_275 p B)

@[reducible] noncomputable def ec42542_1362_1_282 :
    Nat :=
  Nat.add ec42542_1362_1_215 ec42542_1362_1_268

@[reducible] noncomputable def ec42542_1362_1_283 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_79 (ec42542_1362_1_82 p) (ec42542_1362_1_281 p B)

@[reducible] noncomputable def ec42542_1362_1_284 :
    Nat :=
  Nat.add ec42542_1362_1_256 ec42542_1362_1_253

@[reducible] noncomputable def ec42542_1362_1_285 :
    Nat :=
  Nat.add ec42542_1362_1_252 ec42542_1362_1_257

@[reducible] noncomputable def ec42542_1362_1_286 :
    Nat :=
  Nat.add ec42542_1362_1_274 ec42542_1362_1_224

@[reducible] noncomputable def ec42542_1362_1_287 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_85 (ec42542_1362_1_78 p) (ec42542_1362_1_283 p B)

@[reducible] noncomputable def ec42542_1362_1_288 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_95 (ec42542_1362_1_18 p) (ec42542_1362_1_287 p B)

@[reducible] noncomputable def ec42542_1362_1_289 :
    Nat :=
  Nat.add ec42542_1362_1_263 ec42542_1362_1_265

@[reducible] noncomputable def ec42542_1362_1_290 :
    Nat :=
  Nat.add ec42542_1362_1_237 ec42542_1362_1_276

@[reducible] noncomputable def ec42542_1362_1_291 :
    Nat :=
  Nat.add ec42542_1362_1_279 ec42542_1362_1_236

@[reducible] noncomputable def ec42542_1362_1_292 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_97 (ec42542_1362_1_15 p) (ec42542_1362_1_288 p B)

@[reducible] noncomputable def ec42542_1362_1_293 :
    Nat :=
  Nat.add ec42542_1362_1_246 ec42542_1362_1_280

@[reducible] noncomputable def ec42542_1362_1_294 :
    Nat :=
  Nat.add ec42542_1362_1_272 ec42542_1362_1_270

@[reducible] noncomputable def ec42542_1362_1_295 :
    Nat :=
  Nat.add ec42542_1362_1_241 ec42542_1362_1_282

@[reducible] noncomputable def ec42542_1362_1_296 :
    Nat :=
  Nat.add ec42542_1362_1_235 ec42542_1362_1_285

@[reducible] noncomputable def ec42542_1362_1_297 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_101 (ec42542_1362_1_120 p) (ec42542_1362_1_292 p B)

@[reducible] noncomputable def ec42542_1362_1_299 :
    Nat :=
  Nat.add ec42542_1362_1_230 ec42542_1362_1_289

@[reducible] noncomputable def ec42542_1362_1_300 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_103 (ec42542_1362_1_102 p) (ec42542_1362_1_297 p B)

@[reducible] noncomputable def ec42542_1362_1_301 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_104 (ec42542_1362_1_56 p) (ec42542_1362_1_300 p B)

@[reducible] noncomputable def ec42542_1362_1_302 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_107 (ec42542_1362_1_90 p) (ec42542_1362_1_301 p B)

@[reducible] noncomputable def ec42542_1362_1_303 :
    Nat :=
  Nat.add ec42542_1362_1_277 ec42542_1362_1_290

@[reducible] noncomputable def ec42542_1362_1_304 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_109 (ec42542_1362_1_37 p) (ec42542_1362_1_302 p B)

@[reducible] noncomputable def ec42542_1362_1_305 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_113 (ec42542_1362_1_92 p) (ec42542_1362_1_304 p B)

@[reducible] noncomputable def ec42542_1362_1_306 :
    Nat :=
  Nat.add ec42542_1362_1_284 ec42542_1362_1_291

@[reducible] noncomputable def ec42542_1362_1_307 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_116 (ec42542_1362_1_45 p) (ec42542_1362_1_305 p B)

@[reducible] noncomputable def ec42542_1362_1_308 :
    Nat :=
  Nat.add ec42542_1362_1_294 ec42542_1362_1_286

@[reducible] noncomputable def ec42542_1362_1_309 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_119 (ec42542_1362_1_91 p) (ec42542_1362_1_307 p B)

@[reducible] noncomputable def ec42542_1362_1_310 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_121 ec42542_1362_1_19 (ec42542_1362_1_309 p B)

@[reducible] noncomputable def ec42542_1362_1_311 :
    Nat :=
  Nat.add ec42542_1362_1_295 ec42542_1362_1_293

@[reducible] noncomputable def ec42542_1362_1_312 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_123) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_123 ec42542_1362_1_14 (ec42542_1362_1_310 p B)

@[reducible] noncomputable def ec42542_1362_1_313 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52853489688039954705749972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52853489688039954705749972) ec42542_1362_1_130) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52853489688039954705749972) ec42542_1362_1_130 ec42542_1362_1_12 (ec42542_1362_1_312 p B)

@[reducible] noncomputable def ec42542_1362_1_314 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52853489688039954705749972) ec42542_1362_1_132 (ec42542_1362_1_313 p B)

@[reducible] noncomputable def ec42542_1362_1_330 :
    Nat :=
  Nat.add ec42542_1362_1_296 ec42542_1362_1_306

@[reducible] noncomputable def ec42542_1362_1_331 :
    Nat :=
  Nat.add ec42542_1362_1_299 ec42542_1362_1_308

@[reducible] noncomputable def ec42542_1362_1_334 :
    Nat :=
  Nat.add ec42542_1362_1_303 ec42542_1362_1_330

@[reducible] noncomputable def ec42542_1362_1_335 :
    Nat :=
  Nat.add ec42542_1362_1_311 ec42542_1362_1_331

@[reducible] noncomputable def ec42542_1492_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_5 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

@[reducible] noncomputable def ec42542_1492_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_12 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec42542_1492_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_17 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_7 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec42542_1492_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1492_1_3

@[reducible] noncomputable def ec42542_1492_1_19 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_7 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec42542_1492_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_2

@[reducible] noncomputable def ec42542_1492_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_18

@[reducible] noncomputable def ec42542_1492_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec42542_1492_1_9

@[reducible] noncomputable def ec42542_1492_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_18

@[reducible] noncomputable def ec42542_1492_1_27 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_17 p)

@[reducible] noncomputable def ec42542_1492_1_28 :
    Nat :=
  ec42542_1492_1_23 (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_22

@[reducible] noncomputable def ec42542_1492_1_30 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_19 p)

@[reducible] noncomputable def ec42542_1492_1_32 :
    Nat :=
  ec42542_1492_1_26 (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec42542_1492_1_25

@[reducible] noncomputable def ec42542_1492_1_34 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec42542_1492_1_28

@[reducible] noncomputable def ec42542_1492_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_29

@[reducible] noncomputable def ec42542_1492_1_36 :
    Nat :=
  ec42542_1492_1_26 ec42542_1492_1_3

@[reducible] noncomputable def ec42542_1492_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1492_1_32

@[reducible] noncomputable def ec42542_1492_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_35

@[reducible] noncomputable def ec42542_1492_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec42542_1492_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) (nat_lit 1) ec42542_1492_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1321337242203014873242468))

@[reducible] noncomputable def ec42542_1492_1_41 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec42542_1492_1_37

@[reducible] noncomputable def ec42542_1492_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_38

@[reducible] noncomputable def ec42542_1492_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_44

@[reducible] noncomputable def ec42542_1492_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_42 (ec42542_1492_1_17 p)

@[reducible] noncomputable def ec42542_1492_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_45

@[reducible] noncomputable def ec42542_1492_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_48

@[reducible] noncomputable def ec42542_1492_1_51 :
    Nat :=
  Nat.add ec42542_1492_1_34 ec42542_1492_1_36

@[reducible] noncomputable def ec42542_1492_1_52 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec42542_1492_1_53 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_42 (OAI.NumberTheory.ABC.Effective.Params.X p) ec42542_1492_1_16

@[reducible] noncomputable def ec42542_1492_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_49

@[reducible] noncomputable def ec42542_1492_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec42542_1492_1_52

@[reducible] noncomputable def ec42542_1492_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_53 p)

@[reducible] noncomputable def ec42542_1492_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_47 p ec42542_1492_1_15

@[reducible] noncomputable def ec42542_1492_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_47 p ec42542_1492_1_20

@[reducible] noncomputable def ec42542_1492_1_59 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec42542_1492_1_42 (ec42542_1492_1_19 p) ec42542_1492_1_21

@[reducible] noncomputable def ec42542_1492_1_61 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec42542_1492_1_59 p)

@[reducible] noncomputable def ec42542_1492_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_54

@[reducible] noncomputable def ec42542_1492_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec42542_1492_1_58 p)

@[reducible] noncomputable def ec42542_1492_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_58 p)

@[reducible] noncomputable def ec42542_1492_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_57 p)

@[reducible] noncomputable def ec42542_1492_1_68 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_59 p)

@[reducible] noncomputable def ec42542_1492_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_62

@[reducible] noncomputable def ec42542_1492_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_64 p)

@[reducible] noncomputable def ec42542_1492_1_71 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_61 p)

@[reducible] noncomputable def ec42542_1492_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_69

@[reducible] noncomputable def ec42542_1492_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_72

@[reducible] noncomputable def ec42542_1492_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_73

@[reducible] noncomputable def ec42542_1492_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_75

@[reducible] noncomputable def ec42542_1492_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_76

@[reducible] noncomputable def ec42542_1492_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_77

@[reducible] noncomputable def ec42542_1492_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_2 ec42542_1492_1_55 ec42542_1492_1_40

@[reducible] noncomputable def ec42542_1492_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec42542_1492_1_78

@[reducible] noncomputable def ec42542_1492_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_79

@[reducible] noncomputable def ec42542_1492_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_82

@[reducible] noncomputable def ec42542_1492_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec42542_1492_1_83

@[reducible] noncomputable def ec42542_1492_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec42542_1492_1_83

@[reducible] noncomputable def ec42542_1492_1_86 :
    Nat :=
  ec42542_1492_1_84 (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_87 :
    Nat :=
  ec42542_1492_1_85 (nat_lit 1)

@[reducible] noncomputable def ec42542_1492_1_88 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec42542_1492_1_87

@[reducible] noncomputable def ec42542_1492_1_89 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_2

@[reducible] noncomputable def ec42542_1492_1_90 :
    Nat :=
  Nat.add (nat_lit 0) ec42542_1492_1_87

@[reducible] noncomputable def ec42542_1492_1_91 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_2

@[reducible] noncomputable def ec42542_1492_1_92 :
    Nat :=
  Nat.mul (nat_lit 69) ec42542_1492_1_86

@[reducible] noncomputable def ec42542_1492_1_93 :
    Nat :=
  Nat.mul (nat_lit 100) ec42542_1492_1_89

@[reducible] noncomputable def ec42542_1492_1_94 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_22

@[reducible] noncomputable def ec42542_1492_1_95 :
    Nat :=
  Nat.mul (nat_lit 594) ec42542_1492_1_91

@[reducible] noncomputable def ec42542_1492_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_22) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_22 (ec42542_1492_1_5 B) ec42542_1492_1_80

@[reducible] noncomputable def ec42542_1492_1_97 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_22

@[reducible] noncomputable def ec42542_1492_1_98 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 94242534640509239988916)) ec42542_1492_1_90

@[reducible] noncomputable def ec42542_1492_1_99 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec42542_1492_1_52 (ec42542_1492_1_57 p)

@[reducible] noncomputable def ec42542_1492_1_100 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_29

@[reducible] noncomputable def ec42542_1492_1_101 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_29

@[reducible] noncomputable def ec42542_1492_1_102 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec42542_1492_1_99 p)

@[reducible] noncomputable def ec42542_1492_1_103 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_35

@[reducible] noncomputable def ec42542_1492_1_104 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_35

@[reducible] noncomputable def ec42542_1492_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec42542_1492_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec42542_1492_1_3 ec42542_1492_1_78 ec42542_1492_1_39

@[reducible] noncomputable def ec42542_1492_1_106 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_38

@[reducible] noncomputable def ec42542_1492_1_107 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_38

@[reducible] noncomputable def ec42542_1492_1_108 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1492_1_107

@[reducible] noncomputable def ec42542_1492_1_109 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_44

@[reducible] noncomputable def ec42542_1492_1_110 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_44

@[reducible] noncomputable def ec42542_1492_1_111 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_45

@[reducible] noncomputable def ec42542_1492_1_112 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_45

@[reducible] noncomputable def ec42542_1492_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec42542_1492_1_18 ec42542_1492_1_105

@[reducible] noncomputable def ec42542_1492_1_116 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_48

@[reducible] noncomputable def ec42542_1492_1_117 :
    Nat :=
  Nat.mul (nat_lit 256) ec42542_1492_1_111

@[reducible] noncomputable def ec42542_1492_1_118 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_48

@[reducible] noncomputable def ec42542_1492_1_120 :
    Nat :=
  Nat.mul (nat_lit 10) ec42542_1492_1_112

@[reducible] noncomputable def ec42542_1492_1_121 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_49

@[reducible] noncomputable def ec42542_1492_1_122 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_49

@[reducible] noncomputable def ec42542_1492_1_123 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_54

@[reducible] noncomputable def ec42542_1492_1_124 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_54

@[reducible] noncomputable def ec42542_1492_1_125 :
    Nat :=
  Nat.mul (nat_lit 65536) ec42542_1492_1_122

@[reducible] noncomputable def ec42542_1492_1_126 :
    Nat :=
  Nat.mul (nat_lit 214) ec42542_1492_1_124

@[reducible] noncomputable def ec42542_1492_1_127 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_62

@[reducible] noncomputable def ec42542_1492_1_128 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_62

@[reducible] noncomputable def ec42542_1492_1_129 :
    Nat :=
  Nat.mul (nat_lit 300) ec42542_1492_1_123

@[reducible] noncomputable def ec42542_1492_1_130 :
    Nat :=
  Nat.mul (nat_lit 65536) ec42542_1492_1_128

@[reducible] noncomputable def ec42542_1492_1_131 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_69

@[reducible] noncomputable def ec42542_1492_1_132 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_69

@[reducible] noncomputable def ec42542_1492_1_133 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_72

@[reducible] noncomputable def ec42542_1492_1_134 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_72

@[reducible] noncomputable def ec42542_1492_1_135 :
    Nat :=
  Nat.mul (nat_lit 10000) ec42542_1492_1_132

@[reducible] noncomputable def ec42542_1492_1_136 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_73

@[reducible] noncomputable def ec42542_1492_1_137 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_73

@[reducible] noncomputable def ec42542_1492_1_138 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_75

@[reducible] noncomputable def ec42542_1492_1_139 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_75

@[reducible] noncomputable def ec42542_1492_1_140 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_76

@[reducible] noncomputable def ec42542_1492_1_141 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_76

@[reducible] noncomputable def ec42542_1492_1_142 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_77

@[reducible] noncomputable def ec42542_1492_1_143 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_77

@[reducible] noncomputable def ec42542_1492_1_144 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_79

@[reducible] noncomputable def ec42542_1492_1_145 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_79

@[reducible] noncomputable def ec42542_1492_1_146 :
    Nat :=
  ec42542_1492_1_85 ec42542_1492_1_82

@[reducible] noncomputable def ec42542_1492_1_147 :
    Nat :=
  ec42542_1492_1_84 ec42542_1492_1_82

@[reducible] noncomputable def ec42542_1492_1_148 :
    Nat :=
  Nat.mul (nat_lit 100) ec42542_1492_1_147

@[reducible] noncomputable def ec42542_1492_1_149 :
    Nat :=
  Nat.add ec42542_1492_1_92 ec42542_1492_1_93

@[reducible] noncomputable def ec42542_1492_1_150 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1369020825599999772592)) ec42542_1492_1_149

@[reducible] noncomputable def ec42542_1492_1_151 :
    Nat :=
  Nat.add ec42542_1492_1_97 ec42542_1492_1_100

@[reducible] noncomputable def ec42542_1492_1_152 :
    Nat :=
  Nat.add ec42542_1492_1_91 ec42542_1492_1_106

@[reducible] noncomputable def ec42542_1492_1_153 :
    Nat :=
  ec42542_1492_1_0 ec42542_1492_1_151

@[reducible] noncomputable def ec42542_1492_1_154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41231686041599993148799)) ec42542_1492_1_152

@[reducible] noncomputable def ec42542_1492_1_155 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_29 (ec42542_1492_1_102 p) (ec42542_1492_1_96 B)

@[reducible] noncomputable def ec42542_1492_1_156 :
    Nat :=
  Nat.add ec42542_1492_1_95 ec42542_1492_1_117

@[reducible] noncomputable def ec42542_1492_1_157 :
    Nat :=
  Nat.add ec42542_1492_1_116 ec42542_1492_1_94

@[reducible] noncomputable def ec42542_1492_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 161061273599999973249)) ec42542_1492_1_156

@[reducible] noncomputable def ec42542_1492_1_159 :
    Nat :=
  ec42542_1492_1_0 ec42542_1492_1_157

@[reducible] noncomputable def ec42542_1492_1_160 :
    Nat :=
  Nat.add ec42542_1492_1_108 ec42542_1492_1_110

@[reducible] noncomputable def ec42542_1492_1_161 :
    Nat :=
  Nat.add ec42542_1492_1_120 ec42542_1492_1_109

@[reducible] noncomputable def ec42542_1492_1_162 :
    Nat :=
  ec42542_1492_1_6 ec42542_1492_1_161

@[reducible] noncomputable def ec42542_1492_1_163 :
    Nat :=
  Nat.add ec42542_1492_1_138 ec42542_1492_1_88

@[reducible] noncomputable def ec42542_1492_1_164 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_35 ec42542_1492_1_10 (ec42542_1492_1_155 p B)

@[reducible] noncomputable def ec42542_1492_1_165 :
    Nat :=
  Nat.add ec42542_1492_1_134 ec42542_1492_1_106

@[reducible] noncomputable def ec42542_1492_1_166 :
    Nat :=
  Nat.add ec42542_1492_1_142 ec42542_1492_1_88

@[reducible] noncomputable def ec42542_1492_1_167 :
    Nat :=
  Nat.add ec42542_1492_1_129 ec42542_1492_1_121

@[reducible] noncomputable def ec42542_1492_1_168 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13743895347199999999)) ec42542_1492_1_167

@[reducible] noncomputable def ec42542_1492_1_169 :
    Nat :=
  Nat.add ec42542_1492_1_104 ec42542_1492_1_145

@[reducible] noncomputable def ec42542_1492_1_170 :
    Nat :=
  ec42542_1492_1_6 ec42542_1492_1_169

@[reducible] noncomputable def ec42542_1492_1_171 :
    Nat :=
  Nat.add ec42542_1492_1_133 ec42542_1492_1_126

@[reducible] noncomputable def ec42542_1492_1_172 :
    Nat :=
  Nat.add ec42542_1492_1_135 ec42542_1492_1_127

@[reducible] noncomputable def ec42542_1492_1_173 :
    Nat :=
  ec42542_1492_1_0 ec42542_1492_1_171

@[reducible] noncomputable def ec42542_1492_1_174 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_38 ec42542_1492_1_9 (ec42542_1492_1_164 p B)

@[reducible] noncomputable def ec42542_1492_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20971519999)) ec42542_1492_1_172

@[reducible] noncomputable def ec42542_1492_1_176 :
    Nat :=
  Nat.add ec42542_1492_1_136 ec42542_1492_1_131

@[reducible] noncomputable def ec42542_1492_1_177 :
    Nat :=
  ec42542_1492_1_1 ec42542_1492_1_176

@[reducible] noncomputable def ec42542_1492_1_178 :
    Nat :=
  Nat.add ec42542_1492_1_144 ec42542_1492_1_124

@[reducible] noncomputable def ec42542_1492_1_179 :
    Nat :=
  Nat.add ec42542_1492_1_148 ec42542_1492_1_118

@[reducible] noncomputable def ec42542_1492_1_180 :
    Nat :=
  Nat.add ec42542_1492_1_139 ec42542_1492_1_137

@[reducible] noncomputable def ec42542_1492_1_181 :
    Nat :=
  ec42542_1492_1_6 ec42542_1492_1_178

@[reducible] noncomputable def ec42542_1492_1_182 :
    Nat :=
  ec42542_1492_1_0 ec42542_1492_1_179

@[reducible] noncomputable def ec42542_1492_1_183 :
    Nat :=
  ec42542_1492_1_1 ec42542_1492_1_180

@[reducible] noncomputable def ec42542_1492_1_184 :
    Nat :=
  Nat.add ec42542_1492_1_143 ec42542_1492_1_140

@[reducible] noncomputable def ec42542_1492_1_185 :
    Nat :=
  ec42542_1492_1_4 ec42542_1492_1_184

@[reducible] noncomputable def ec42542_1492_1_186 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_44 ec42542_1492_1_13 (ec42542_1492_1_174 p B)

@[reducible] noncomputable def ec42542_1492_1_187 :
    Nat :=
  Nat.add ec42542_1492_1_141 ec42542_1492_1_146

@[reducible] noncomputable def ec42542_1492_1_188 :
    Nat :=
  ec42542_1492_1_4 ec42542_1492_1_187

@[reducible] noncomputable def ec42542_1492_1_189 :
    Nat :=
  Nat.add ec42542_1492_1_160 ec42542_1492_1_103

@[reducible] noncomputable def ec42542_1492_1_190 :
    Nat :=
  ec42542_1492_1_6 ec42542_1492_1_189

@[reducible] noncomputable def ec42542_1492_1_192 :
    Nat :=
  Nat.add ec42542_1492_1_101 ec42542_1492_1_165

@[reducible] noncomputable def ec42542_1492_1_193 :
    Nat :=
  ec42542_1492_1_0 ec42542_1492_1_192

@[reducible] noncomputable def ec42542_1492_1_194 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_45 ec42542_1492_1_11 (ec42542_1492_1_186 p B)

@[reducible] noncomputable def ec42542_1492_1_195 :
    Nat :=
  Nat.add ec42542_1492_1_125 ec42542_1492_1_163

@[reducible] noncomputable def ec42542_1492_1_196 :
    Nat :=
  ec42542_1492_1_1 ec42542_1492_1_195

@[reducible] noncomputable def ec42542_1492_1_197 :
    Nat :=
  Nat.add ec42542_1492_1_130 ec42542_1492_1_166

@[reducible] noncomputable def ec42542_1492_1_198 :
    Nat :=
  ec42542_1492_1_4 ec42542_1492_1_197

@[reducible] noncomputable def ec42542_1492_1_199 :
    Nat :=
  Nat.add ec42542_1492_1_153 ec42542_1492_1_159

@[reducible] noncomputable def ec42542_1492_1_200 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_48 (ec42542_1492_1_56 p) (ec42542_1492_1_194 p B)

@[reducible] noncomputable def ec42542_1492_1_201 :
    Nat :=
  Nat.add ec42542_1492_1_193 ec42542_1492_1_98

@[reducible] noncomputable def ec42542_1492_1_202 :
    Nat :=
  Nat.add ec42542_1492_1_158 ec42542_1492_1_181

@[reducible] noncomputable def ec42542_1492_1_203 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_49 (ec42542_1492_1_66 p) (ec42542_1492_1_200 p B)

@[reducible] noncomputable def ec42542_1492_1_204 :
    Nat :=
  Nat.add ec42542_1492_1_190 ec42542_1492_1_154

@[reducible] noncomputable def ec42542_1492_1_205 :
    Nat :=
  Nat.add ec42542_1492_1_173 ec42542_1492_1_170

@[reducible] noncomputable def ec42542_1492_1_206 :
    Nat :=
  Nat.add ec42542_1492_1_182 ec42542_1492_1_168

@[reducible] noncomputable def ec42542_1492_1_207 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_54 (ec42542_1492_1_27 p) (ec42542_1492_1_203 p B)

@[reducible] noncomputable def ec42542_1492_1_208 :
    Nat :=
  Nat.add ec42542_1492_1_183 ec42542_1492_1_185

@[reducible] noncomputable def ec42542_1492_1_209 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_62 (ec42542_1492_1_68 p) (ec42542_1492_1_207 p B)

@[reducible] noncomputable def ec42542_1492_1_210 :
    Nat :=
  Nat.add ec42542_1492_1_188 ec42542_1492_1_196

@[reducible] noncomputable def ec42542_1492_1_211 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_69 (ec42542_1492_1_30 p) (ec42542_1492_1_209 p B)

@[reducible] noncomputable def ec42542_1492_1_212 :
    Nat :=
  Nat.add ec42542_1492_1_162 ec42542_1492_1_202

@[reducible] noncomputable def ec42542_1492_1_213 :
    Nat :=
  Nat.add ec42542_1492_1_150 ec42542_1492_1_208

@[reducible] noncomputable def ec42542_1492_1_214 :
    Nat :=
  Nat.add ec42542_1492_1_198 ec42542_1492_1_199

@[reducible] noncomputable def ec42542_1492_1_215 :
    Nat :=
  Nat.add ec42542_1492_1_175 ec42542_1492_1_205

@[reducible] noncomputable def ec42542_1492_1_216 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_72 (ec42542_1492_1_67 p) (ec42542_1492_1_211 p B)

@[reducible] noncomputable def ec42542_1492_1_217 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_73 (ec42542_1492_1_70 p) (ec42542_1492_1_216 p B)

@[reducible] noncomputable def ec42542_1492_1_218 :
    Nat :=
  Nat.add ec42542_1492_1_177 ec42542_1492_1_210

@[reducible] noncomputable def ec42542_1492_1_219 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_75 (ec42542_1492_1_58 p) (ec42542_1492_1_217 p B)

@[reducible] noncomputable def ec42542_1492_1_220 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_76 (ec42542_1492_1_71 p) (ec42542_1492_1_219 p B)

@[reducible] noncomputable def ec42542_1492_1_221 :
    Nat :=
  Nat.add ec42542_1492_1_201 ec42542_1492_1_213

@[reducible] noncomputable def ec42542_1492_1_222 :
    Nat :=
  Nat.add ec42542_1492_1_204 ec42542_1492_1_212

@[reducible] noncomputable def ec42542_1492_1_223 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_77 (ec42542_1492_1_59 p) (ec42542_1492_1_220 p B)

@[reducible] noncomputable def ec42542_1492_1_224 :
    Nat :=
  Nat.add ec42542_1492_1_206 ec42542_1492_1_215

@[reducible] noncomputable def ec42542_1492_1_225 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_79 ec42542_1492_1_81 (ec42542_1492_1_223 p B)

@[reducible] noncomputable def ec42542_1492_1_226 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1321337242203014873242468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1321337242203014873242468) ec42542_1492_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1321337242203014873242468) ec42542_1492_1_82 (ec42542_1492_1_12 p) (ec42542_1492_1_225 p B)

@[reducible] noncomputable def ec42542_1492_1_228 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1321337242203014873242468) ec42542_1492_1_83 (ec42542_1492_1_226 p B)

@[reducible] noncomputable def ec42542_1492_1_241 :
    Nat :=
  Nat.add ec42542_1492_1_218 ec42542_1492_1_214

@[reducible] noncomputable def ec42542_1492_1_242 :
    Nat :=
  Nat.add ec42542_1492_1_221 ec42542_1492_1_224

@[reducible] noncomputable def ec42542_1492_1_243 :
    Nat :=
  Nat.add ec42542_1492_1_222 ec42542_1492_1_241

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec83087_3436_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_3 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

@[reducible] noncomputable def ec83087_3436_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_11 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec83087_3436_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_6

@[reducible] noncomputable def ec83087_3436_1_15 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_4 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec83087_3436_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3436_1_2

@[reducible] noncomputable def ec83087_3436_1_21 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_4 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec83087_3436_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_20

@[reducible] noncomputable def ec83087_3436_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13

@[reducible] noncomputable def ec83087_3436_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_20

@[reducible] noncomputable def ec83087_3436_1_27 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_21 p)

@[reducible] noncomputable def ec83087_3436_1_28 :
    Nat :=
  ec83087_3436_1_23 (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_14

@[reducible] noncomputable def ec83087_3436_1_31 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_15 p)

@[reducible] noncomputable def ec83087_3436_1_32 :
    Nat :=
  ec83087_3436_1_26 (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3436_1_24

@[reducible] noncomputable def ec83087_3436_1_34 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_3436_1_28

@[reducible] noncomputable def ec83087_3436_1_35 :
    Nat :=
  ec83087_3436_1_26 ec83087_3436_1_2

@[reducible] noncomputable def ec83087_3436_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_29

@[reducible] noncomputable def ec83087_3436_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3436_1_32

@[reducible] noncomputable def ec83087_3436_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_36

@[reducible] noncomputable def ec83087_3436_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec83087_3436_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) (nat_lit 1) ec83087_3436_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26426744844060301718156))

@[reducible] noncomputable def ec83087_3436_1_41 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_3436_1_37

@[reducible] noncomputable def ec83087_3436_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_38

@[reducible] noncomputable def ec83087_3436_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_44

@[reducible] noncomputable def ec83087_3436_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_45

@[reducible] noncomputable def ec83087_3436_1_47 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_42 (ec83087_3436_1_15 p)

@[reducible] noncomputable def ec83087_3436_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_6) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_6 (ec83087_3436_1_3 L) ec83087_3436_1_40

@[reducible] noncomputable def ec83087_3436_1_49 :
    Nat :=
  Nat.add ec83087_3436_1_34 ec83087_3436_1_35

@[reducible] noncomputable def ec83087_3436_1_50 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_42 (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3436_1_16

@[reducible] noncomputable def ec83087_3436_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_46

@[reducible] noncomputable def ec83087_3436_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec83087_3436_1_54 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_50 p)

@[reducible] noncomputable def ec83087_3436_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_51

@[reducible] noncomputable def ec83087_3436_1_56 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_47 p ec83087_3436_1_19

@[reducible] noncomputable def ec83087_3436_1_57 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_47 p ec83087_3436_1_17

@[reducible] noncomputable def ec83087_3436_1_58 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3436_1_42 (ec83087_3436_1_21 p) ec83087_3436_1_18

@[reducible] noncomputable def ec83087_3436_1_60 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3436_1_58 p)

@[reducible] noncomputable def ec83087_3436_1_62 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3436_1_56 p)

@[reducible] noncomputable def ec83087_3436_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_55

@[reducible] noncomputable def ec83087_3436_1_65 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_57 p)

@[reducible] noncomputable def ec83087_3436_1_66 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_58 p)

@[reducible] noncomputable def ec83087_3436_1_67 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_56 p)

@[reducible] noncomputable def ec83087_3436_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_63

@[reducible] noncomputable def ec83087_3436_1_69 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_62 p)

@[reducible] noncomputable def ec83087_3436_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3436_1_60 p)

@[reducible] noncomputable def ec83087_3436_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_68

@[reducible] noncomputable def ec83087_3436_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_71

@[reducible] noncomputable def ec83087_3436_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_72

@[reducible] noncomputable def ec83087_3436_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_74

@[reducible] noncomputable def ec83087_3436_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_75

@[reducible] noncomputable def ec83087_3436_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_76

@[reducible] noncomputable def ec83087_3436_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3436_1_77

@[reducible] noncomputable def ec83087_3436_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_78

@[reducible] noncomputable def ec83087_3436_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80

@[reducible] noncomputable def ec83087_3436_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80

@[reducible] noncomputable def ec83087_3436_1_83 :
    Nat :=
  ec83087_3436_1_82 (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_84 :
    Nat :=
  ec83087_3436_1_81 (nat_lit 1)

@[reducible] noncomputable def ec83087_3436_1_85 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_6

@[reducible] noncomputable def ec83087_3436_1_86 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_3436_1_83

@[reducible] noncomputable def ec83087_3436_1_87 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3436_1_83

@[reducible] noncomputable def ec83087_3436_1_88 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_6

@[reducible] noncomputable def ec83087_3436_1_89 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3436_1_84

@[reducible] noncomputable def ec83087_3436_1_90 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_14

@[reducible] noncomputable def ec83087_3436_1_91 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_14

@[reducible] noncomputable def ec83087_3436_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1884850692810185107734)) ec83087_3436_1_87

@[reducible] noncomputable def ec83087_3436_1_93 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_29

@[reducible] noncomputable def ec83087_3436_1_94 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_29

@[reducible] noncomputable def ec83087_3436_1_95 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3436_1_90

@[reducible] noncomputable def ec83087_3436_1_96 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_14) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L)

@[reducible] noncomputable def ec83087_3436_1_97 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_3436_1_91

@[reducible] noncomputable def ec83087_3436_1_98 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_36

@[reducible] noncomputable def ec83087_3436_1_99 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_36

@[reducible] noncomputable def ec83087_3436_1_100 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3436_1_98

@[reducible] noncomputable def ec83087_3436_1_101 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_38

@[reducible] noncomputable def ec83087_3436_1_102 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_38

@[reducible] noncomputable def ec83087_3436_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3436_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_3436_1_2 ec83087_3436_1_77 ec83087_3436_1_39

@[reducible] noncomputable def ec83087_3436_1_104 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_44

@[reducible] noncomputable def ec83087_3436_1_105 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_44

@[reducible] noncomputable def ec83087_3436_1_106 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_45

@[reducible] noncomputable def ec83087_3436_1_107 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3436_1_105

@[reducible] noncomputable def ec83087_3436_1_108 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3436_1_104

@[reducible] noncomputable def ec83087_3436_1_109 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_45

@[reducible] noncomputable def ec83087_3436_1_110 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_46

@[reducible] noncomputable def ec83087_3436_1_111 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_46

@[reducible] noncomputable def ec83087_3436_1_112 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_51

@[reducible] noncomputable def ec83087_3436_1_113 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_51

@[reducible] noncomputable def ec83087_3436_1_114 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3436_1_20 ec83087_3436_1_103

@[reducible] noncomputable def ec83087_3436_1_118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_29) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L)

@[reducible] noncomputable def ec83087_3436_1_119 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_3436_1_113

@[reducible] noncomputable def ec83087_3436_1_120 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_55

@[reducible] noncomputable def ec83087_3436_1_121 :
    Nat :=
  Nat.mul (nat_lit 4) ec83087_3436_1_112

@[reducible] noncomputable def ec83087_3436_1_122 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_55

@[reducible] noncomputable def ec83087_3436_1_123 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_63

@[reducible] noncomputable def ec83087_3436_1_124 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_63

@[reducible] noncomputable def ec83087_3436_1_125 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3436_1_120

@[reducible] noncomputable def ec83087_3436_1_126 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_68

@[reducible] noncomputable def ec83087_3436_1_127 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_68

@[reducible] noncomputable def ec83087_3436_1_128 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3436_1_124

@[reducible] noncomputable def ec83087_3436_1_130 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_71

@[reducible] noncomputable def ec83087_3436_1_131 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_71

@[reducible] noncomputable def ec83087_3436_1_132 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_3436_1_127

@[reducible] noncomputable def ec83087_3436_1_133 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_72

@[reducible] noncomputable def ec83087_3436_1_134 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_72

@[reducible] noncomputable def ec83087_3436_1_135 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_74

@[reducible] noncomputable def ec83087_3436_1_136 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_74

@[reducible] noncomputable def ec83087_3436_1_137 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_75

@[reducible] noncomputable def ec83087_3436_1_138 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_75

@[reducible] noncomputable def ec83087_3436_1_139 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_76

@[reducible] noncomputable def ec83087_3436_1_140 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_76

@[reducible] noncomputable def ec83087_3436_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_36) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L)

@[reducible] noncomputable def ec83087_3436_1_142 :
    Nat :=
  ec83087_3436_1_82 ec83087_3436_1_78

@[reducible] noncomputable def ec83087_3436_1_143 :
    Nat :=
  ec83087_3436_1_81 ec83087_3436_1_78

@[reducible] noncomputable def ec83087_3436_1_144 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3436_1_143

@[reducible] noncomputable def ec83087_3436_1_145 :
    Nat :=
  Nat.add ec83087_3436_1_89 ec83087_3436_1_95

@[reducible] noncomputable def ec83087_3436_1_146 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_38) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L)

@[reducible] noncomputable def ec83087_3436_1_147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27380416511999999914)) ec83087_3436_1_145

@[reducible] noncomputable def ec83087_3436_1_148 :
    Nat :=
  Nat.add ec83087_3436_1_91 ec83087_3436_1_99

@[reducible] noncomputable def ec83087_3436_1_149 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 824633720831999997439)) ec83087_3436_1_148

@[reducible] noncomputable def ec83087_3436_1_150 :
    Nat :=
  Nat.add ec83087_3436_1_109 ec83087_3436_1_88

@[reducible] noncomputable def ec83087_3436_1_151 :
    Nat :=
  Nat.add ec83087_3436_1_85 ec83087_3436_1_111

@[reducible] noncomputable def ec83087_3436_1_152 :
    Nat :=
  ec83087_3436_1_1 ec83087_3436_1_150

@[reducible] noncomputable def ec83087_3436_1_153 :
    Nat :=
  Nat.add ec83087_3436_1_100 ec83087_3436_1_101

@[reducible] noncomputable def ec83087_3436_1_154 :
    Nat :=
  Nat.add ec83087_3436_1_97 ec83087_3436_1_107

@[reducible] noncomputable def ec83087_3436_1_155 :
    Nat :=
  ec83087_3436_1_1 ec83087_3436_1_151

@[reducible] noncomputable def ec83087_3436_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3221225471999999989)) ec83087_3436_1_154

@[reducible] noncomputable def ec83087_3436_1_157 :
    Nat :=
  Nat.add ec83087_3436_1_108 ec83087_3436_1_102

@[reducible] noncomputable def ec83087_3436_1_158 :
    Nat :=
  ec83087_3436_1_7 ec83087_3436_1_157

@[reducible] noncomputable def ec83087_3436_1_159 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_44) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L)

@[reducible] noncomputable def ec83087_3436_1_160 :
    Nat :=
  Nat.add ec83087_3436_1_134 ec83087_3436_1_86

@[reducible] noncomputable def ec83087_3436_1_161 :
    Nat :=
  Nat.add ec83087_3436_1_139 ec83087_3436_1_86

@[reducible] noncomputable def ec83087_3436_1_162 :
    Nat :=
  Nat.add ec83087_3436_1_110 ec83087_3436_1_121

@[reducible] noncomputable def ec83087_3436_1_163 :
    Nat :=
  Nat.add ec83087_3436_1_94 ec83087_3436_1_138

@[reducible] noncomputable def ec83087_3436_1_164 :
    Nat :=
  ec83087_3436_1_1 ec83087_3436_1_162

@[reducible] noncomputable def ec83087_3436_1_165 :
    Nat :=
  Nat.add ec83087_3436_1_119 ec83087_3436_1_122

@[reducible] noncomputable def ec83087_3436_1_166 :
    Nat :=
  ec83087_3436_1_7 ec83087_3436_1_163

@[reducible] noncomputable def ec83087_3436_1_167 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 274877906943999999)) ec83087_3436_1_165

@[reducible] noncomputable def ec83087_3436_1_168 :
    Nat :=
  Nat.add ec83087_3436_1_132 ec83087_3436_1_123

@[reducible] noncomputable def ec83087_3436_1_169 :
    Nat :=
  Nat.add ec83087_3436_1_137 ec83087_3436_1_112

@[reducible] noncomputable def ec83087_3436_1_170 :
    Nat :=
  Nat.add ec83087_3436_1_131 ec83087_3436_1_126

@[reducible] noncomputable def ec83087_3436_1_171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399)) ec83087_3436_1_168

@[reducible] noncomputable def ec83087_3436_1_172 :
    Nat :=
  Nat.add ec83087_3436_1_144 ec83087_3436_1_106

@[reducible] noncomputable def ec83087_3436_1_173 :
    Nat :=
  ec83087_3436_1_5 ec83087_3436_1_170

@[reducible] noncomputable def ec83087_3436_1_174 :
    Nat :=
  ec83087_3436_1_7 ec83087_3436_1_169

@[reducible] noncomputable def ec83087_3436_1_175 :
    Nat :=
  Nat.add ec83087_3436_1_133 ec83087_3436_1_130

@[reducible] noncomputable def ec83087_3436_1_176 :
    Nat :=
  ec83087_3436_1_1 ec83087_3436_1_172

@[reducible] noncomputable def ec83087_3436_1_177 :
    Nat :=
  ec83087_3436_1_5 ec83087_3436_1_175

@[reducible] noncomputable def ec83087_3436_1_178 :
    Nat :=
  Nat.add ec83087_3436_1_140 ec83087_3436_1_136

@[reducible] noncomputable def ec83087_3436_1_179 :
    Nat :=
  Nat.add ec83087_3436_1_135 ec83087_3436_1_142

@[reducible] noncomputable def ec83087_3436_1_180 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_45) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L)

@[reducible] noncomputable def ec83087_3436_1_181 :
    Nat :=
  ec83087_3436_1_0 ec83087_3436_1_178

@[reducible] noncomputable def ec83087_3436_1_182 :
    Nat :=
  Nat.add ec83087_3436_1_155 ec83087_3436_1_92

@[reducible] noncomputable def ec83087_3436_1_183 :
    Nat :=
  Nat.add ec83087_3436_1_153 ec83087_3436_1_93

@[reducible] noncomputable def ec83087_3436_1_184 :
    Nat :=
  ec83087_3436_1_0 ec83087_3436_1_179

@[reducible] noncomputable def ec83087_3436_1_185 :
    Nat :=
  ec83087_3436_1_7 ec83087_3436_1_183

@[reducible] noncomputable def ec83087_3436_1_187 :
    Nat :=
  Nat.add ec83087_3436_1_125 ec83087_3436_1_160

@[reducible] noncomputable def ec83087_3436_1_188 :
    Nat :=
  ec83087_3436_1_5 ec83087_3436_1_187

@[reducible] noncomputable def ec83087_3436_1_189 :
    Nat :=
  Nat.add ec83087_3436_1_128 ec83087_3436_1_161

@[reducible] noncomputable def ec83087_3436_1_190 :
    Nat :=
  ec83087_3436_1_0 ec83087_3436_1_189

@[reducible] noncomputable def ec83087_3436_1_191 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L)

@[reducible] noncomputable def ec83087_3436_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L)

@[reducible] noncomputable def ec83087_3436_1_193 :
    Nat :=
  Nat.add ec83087_3436_1_156 ec83087_3436_1_174

@[reducible] noncomputable def ec83087_3436_1_194 :
    Nat :=
  Nat.add ec83087_3436_1_185 ec83087_3436_1_149

@[reducible] noncomputable def ec83087_3436_1_195 :
    Nat :=
  Nat.add ec83087_3436_1_171 ec83087_3436_1_166

@[reducible] noncomputable def ec83087_3436_1_196 :
    Nat :=
  Nat.add ec83087_3436_1_176 ec83087_3436_1_164

@[reducible] noncomputable def ec83087_3436_1_197 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L)

@[reducible] noncomputable def ec83087_3436_1_198 :
    Nat :=
  Nat.add ec83087_3436_1_173 ec83087_3436_1_184

@[reducible] noncomputable def ec83087_3436_1_199 :
    Nat :=
  Nat.add ec83087_3436_1_190 ec83087_3436_1_152

@[reducible] noncomputable def ec83087_3436_1_200 :
    Nat :=
  Nat.add ec83087_3436_1_177 ec83087_3436_1_181

@[reducible] noncomputable def ec83087_3436_1_201 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L)

@[reducible] noncomputable def ec83087_3436_1_202 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L)

@[reducible] noncomputable def ec83087_3436_1_203 :
    Nat :=
  Nat.add ec83087_3436_1_158 ec83087_3436_1_193

@[reducible] noncomputable def ec83087_3436_1_204 :
    Nat :=
  Nat.add ec83087_3436_1_147 ec83087_3436_1_200

@[reducible] noncomputable def ec83087_3436_1_205 :
    Nat :=
  Nat.add ec83087_3436_1_167 ec83087_3436_1_195

@[reducible] noncomputable def ec83087_3436_1_206 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L)

@[reducible] noncomputable def ec83087_3436_1_207 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L)

@[reducible] noncomputable def ec83087_3436_1_208 :
    Nat :=
  Nat.add ec83087_3436_1_188 ec83087_3436_1_199

@[reducible] noncomputable def ec83087_3436_1_209 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L)

@[reducible] noncomputable def ec83087_3436_1_210 :
    Nat :=
  Nat.add ec83087_3436_1_182 ec83087_3436_1_204

@[reducible] noncomputable def ec83087_3436_1_211 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L)

@[reducible] noncomputable def ec83087_3436_1_212 :
    Nat :=
  Nat.add ec83087_3436_1_194 ec83087_3436_1_203

@[reducible] noncomputable def ec83087_3436_1_213 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L)

@[reducible] noncomputable def ec83087_3436_1_214 :
    Nat :=
  Nat.add ec83087_3436_1_196 ec83087_3436_1_205

@[reducible] noncomputable def ec83087_3436_1_215 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) ec83087_3436_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L)

@[reducible] noncomputable def ec83087_3436_1_216 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

@[reducible] noncomputable def ec83087_3436_1_229 :
    Nat :=
  Nat.add ec83087_3436_1_198 ec83087_3436_1_208

@[reducible] noncomputable def ec83087_3436_1_230 :
    Nat :=
  Nat.add ec83087_3436_1_210 ec83087_3436_1_214

@[reducible] noncomputable def ec83087_3436_1_231 :
    Nat :=
  Nat.add ec83087_3436_1_212 ec83087_3436_1_229

@[reducible] noncomputable def ec83087_3744_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_22 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

@[reducible] noncomputable def ec83087_3744_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_29 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec83087_3744_1_30 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Nat :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.ABC.Decoder.Root.step (OAI.NumberTheory.ABC.Effective.Params.s p) r

@[reducible] noncomputable def ec83087_3744_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_3744_1_17

@[reducible] noncomputable def ec83087_3744_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_0

@[reducible] noncomputable def ec83087_3744_1_37 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_18 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec83087_3744_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_1

@[reducible] noncomputable def ec83087_3744_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_19

@[reducible] noncomputable def ec83087_3744_1_41 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_18 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec83087_3744_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_9

@[reducible] noncomputable def ec83087_3744_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_3744_1_9

@[reducible] noncomputable def ec83087_3744_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_3744_1_10

@[reducible] noncomputable def ec83087_3744_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3744_1_2

@[reducible] noncomputable def ec83087_3744_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_14

@[reducible] noncomputable def ec83087_3744_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_3744_1_20

@[reducible] noncomputable def ec83087_3744_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_3744_1_6

@[reducible] noncomputable def ec83087_3744_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec83087_3744_1_11

@[reducible] noncomputable def ec83087_3744_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_3744_1_13

@[reducible] noncomputable def ec83087_3744_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_5

@[reducible] noncomputable def ec83087_3744_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3744_1_25

@[reducible] noncomputable def ec83087_3744_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_49

@[reducible] noncomputable def ec83087_3744_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_49

@[reducible] noncomputable def ec83087_3744_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3744_1_28

@[reducible] noncomputable def ec83087_3744_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_51

@[reducible] noncomputable def ec83087_3744_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3744_1_26

@[reducible] noncomputable def ec83087_3744_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_51

@[reducible] noncomputable def ec83087_3744_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec83087_3744_1_28

@[reducible] noncomputable def ec83087_3744_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec83087_3744_1_27

@[reducible] noncomputable def ec83087_3744_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3744_1_25

@[reducible] noncomputable def ec83087_3744_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3744_1_25

@[reducible] noncomputable def ec83087_3744_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_46

@[reducible] noncomputable def ec83087_3744_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_46

@[reducible] noncomputable def ec83087_3744_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3744_1_28

@[reducible] noncomputable def ec83087_3744_1_71 :
    Nat :=
  ec83087_3744_1_63 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_72 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_18 (ec83087_3744_1_30 p r)

@[reducible] noncomputable def ec83087_3744_1_73 :
    Nat :=
  ec83087_3744_1_69 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_3744_1_50

@[reducible] noncomputable def ec83087_3744_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_38

@[reducible] noncomputable def ec83087_3744_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_40

@[reducible] noncomputable def ec83087_3744_1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_37 p)

@[reducible] noncomputable def ec83087_3744_1_78 :
    Nat :=
  ec83087_3744_1_68 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_3744_1_52

@[reducible] noncomputable def ec83087_3744_1_80 :
    Nat :=
  ec83087_3744_1_58 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_3744_1_33

@[reducible] noncomputable def ec83087_3744_1_83 :
    Nat :=
  ec83087_3744_1_57 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_55

@[reducible] noncomputable def ec83087_3744_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_47

@[reducible] noncomputable def ec83087_3744_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_42

@[reducible] noncomputable def ec83087_3744_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_36

@[reducible] noncomputable def ec83087_3744_1_88 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p)

@[reducible] noncomputable def ec83087_3744_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_3744_1_44

@[reducible] noncomputable def ec83087_3744_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_81

@[reducible] noncomputable def ec83087_3744_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_86

@[reducible] noncomputable def ec83087_3744_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_89

@[reducible] noncomputable def ec83087_3744_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_74

@[reducible] noncomputable def ec83087_3744_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_79

@[reducible] noncomputable def ec83087_3744_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_86

@[reducible] noncomputable def ec83087_3744_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_79

@[reducible] noncomputable def ec83087_3744_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_89

@[reducible] noncomputable def ec83087_3744_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3744_1_59

@[reducible] noncomputable def ec83087_3744_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_81

@[reducible] noncomputable def ec83087_3744_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_74

@[reducible] noncomputable def ec83087_3744_1_112 :
    Nat :=
  ec83087_3744_1_58 ec83087_3744_1_20

@[reducible] noncomputable def ec83087_3744_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_76

@[reducible] noncomputable def ec83087_3744_1_115 :
    Nat :=
  ec83087_3744_1_69 ec83087_3744_1_2

@[reducible] noncomputable def ec83087_3744_1_116 :
    Nat :=
  ec83087_3744_1_111 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_117 :
    Nat :=
  ec83087_3744_1_99 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_119 :
    Nat :=
  ec83087_3744_1_110 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86

@[reducible] noncomputable def ec83087_3744_1_121 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_3744_1_88 p)

@[reducible] noncomputable def ec83087_3744_1_123 :
    Nat :=
  ec83087_3744_1_90 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_124 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_72 p r)

@[reducible] noncomputable def ec83087_3744_1_125 :
    Nat :=
  ec83087_3744_1_106 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_126 :
    Nat :=
  ec83087_3744_1_63 ec83087_3744_1_11

@[reducible] noncomputable def ec83087_3744_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_85

@[reducible] noncomputable def ec83087_3744_1_128 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec83087_3744_1_78

@[reducible] noncomputable def ec83087_3744_1_129 :
    Nat :=
  ec83087_3744_1_107 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_130 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3744_1_88 p)

@[reducible] noncomputable def ec83087_3744_1_131 :
    Nat :=
  ec83087_3744_1_93 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_73

@[reducible] noncomputable def ec83087_3744_1_134 :
    Nat :=
  ec83087_3744_1_108 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_135 :
    Nat :=
  ec83087_3744_1_61 ec83087_3744_1_11

@[reducible] noncomputable def ec83087_3744_1_136 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_3744_1_83

@[reducible] noncomputable def ec83087_3744_1_137 :
    Nat :=
  ec83087_3744_1_105 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_138 :
    Nat :=
  ec83087_3744_1_103 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_75

@[reducible] noncomputable def ec83087_3744_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_87

@[reducible] noncomputable def ec83087_3744_1_142 :
    Nat :=
  ec83087_3744_1_57 ec83087_3744_1_20

@[reducible] noncomputable def ec83087_3744_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_84

@[reducible] noncomputable def ec83087_3744_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_114

@[reducible] noncomputable def ec83087_3744_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3744_1_92

@[reducible] noncomputable def ec83087_3744_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_114

@[reducible] noncomputable def ec83087_3744_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_143

@[reducible] noncomputable def ec83087_3744_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_143

@[reducible] noncomputable def ec83087_3744_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_140

@[reducible] noncomputable def ec83087_3744_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  ec83087_3744_1_15 ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec83087_3744_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec83087_3744_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_139

@[reducible] noncomputable def ec83087_3744_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec83087_3744_1_155 :
    Nat :=
  ec83087_3744_1_93 ec83087_3744_1_9

@[reducible] noncomputable def ec83087_3744_1_156 :
    Nat :=
  ec83087_3744_1_99 ec83087_3744_1_10

@[reducible] noncomputable def ec83087_3744_1_157 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_126

@[reducible] noncomputable def ec83087_3744_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec83087_3744_1_159 :
    Nat :=
  ec83087_3744_1_108 ec83087_3744_1_10

@[reducible] noncomputable def ec83087_3744_1_160 :
    Nat :=
  ec83087_3744_1_144 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_161 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3744_1_134

@[reducible] noncomputable def ec83087_3744_1_162 :
    Nat :=
  ec83087_3744_1_107 ec83087_3744_1_13

@[reducible] noncomputable def ec83087_3744_1_163 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_112

@[reducible] noncomputable def ec83087_3744_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224))

@[reducible] noncomputable def ec83087_3744_1_165 :
    Nat :=
  ec83087_3744_1_148 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_166 :
    Nat :=
  ec83087_3744_1_106 ec83087_3744_1_9

@[reducible] noncomputable def ec83087_3744_1_167 :
    Nat :=
  ec83087_3744_1_149 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960))

@[reducible] noncomputable def ec83087_3744_1_169 :
    Nat :=
  ec83087_3744_1_111 ec83087_3744_1_6

@[reducible] noncomputable def ec83087_3744_1_170 :
    Nat :=
  ec83087_3744_1_105 ec83087_3744_1_13

@[reducible] noncomputable def ec83087_3744_1_171 :
    Nat :=
  ec83087_3744_1_103 ec83087_3744_1_6

@[reducible] noncomputable def ec83087_3744_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec83087_3744_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3744_1_67 ec83087_3744_1_27

@[reducible] noncomputable def ec83087_3744_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec83087_3744_1_175 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_3744_1_116

@[reducible] noncomputable def ec83087_3744_1_176 :
    Nat :=
  ec83087_3744_1_110 ec83087_3744_1_17

@[reducible] noncomputable def ec83087_3744_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2470228))

@[reducible] noncomputable def ec83087_3744_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec83087_3744_1_179 :
    Nat :=
  Nat.mul (nat_lit 20493) ec83087_3744_1_123

@[reducible] noncomputable def ec83087_3744_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_127

@[reducible] noncomputable def ec83087_3744_1_181 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3744_1_129

@[reducible] noncomputable def ec83087_3744_1_182 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_3744_1_131

@[reducible] noncomputable def ec83087_3744_1_183 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_3744_1_135

@[reducible] noncomputable def ec83087_3744_1_184 :
    Nat :=
  ec83087_3744_1_90 ec83087_3744_1_17

@[reducible] noncomputable def ec83087_3744_1_185 :
    Nat :=
  ec83087_3744_1_147 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_153

@[reducible] noncomputable def ec83087_3744_1_188 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_88 p) ec83087_3744_1_32

@[reducible] noncomputable def ec83087_3744_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_153

@[reducible] noncomputable def ec83087_3744_1_190 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec83087_3744_1_133

@[reducible] noncomputable def ec83087_3744_1_192 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_15 (ec83087_3744_1_88 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec83087_3744_1_195 :
    Nat :=
  ec83087_3744_1_110 ec83087_3744_1_33

@[reducible] noncomputable def ec83087_3744_1_196 :
    Nat :=
  ec83087_3744_1_147 ec83087_3744_1_19

@[reducible] noncomputable def ec83087_3744_1_197 :
    Nat :=
  ec83087_3744_1_108 ec83087_3744_1_44

@[reducible] noncomputable def ec83087_3744_1_198 :
    Nat :=
  ec83087_3744_1_149 ec83087_3744_1_5

@[reducible] noncomputable def ec83087_3744_1_199 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_170

@[reducible] noncomputable def ec83087_3744_1_200 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_156

@[reducible] noncomputable def ec83087_3744_1_201 :
    Nat :=
  ec83087_3744_1_93 ec83087_3744_1_42

@[reducible] noncomputable def ec83087_3744_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_150

@[reducible] noncomputable def ec83087_3744_1_203 :
    Nat :=
  Nat.mul (nat_lit 439875) ec83087_3744_1_160

@[reducible] noncomputable def ec83087_3744_1_204 :
    Nat :=
  ec83087_3744_1_105 ec83087_3744_1_52

@[reducible] noncomputable def ec83087_3744_1_205 :
    Nat :=
  ec83087_3744_1_90 ec83087_3744_1_33

@[reducible] noncomputable def ec83087_3744_1_206 :
    Nat :=
  ec83087_3744_1_148 ec83087_3744_1_5

@[reducible] noncomputable def ec83087_3744_1_207 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_3744_1_169

@[reducible] noncomputable def ec83087_3744_1_208 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_185

@[reducible] noncomputable def ec83087_3744_1_209 :
    Nat :=
  ec83087_3744_1_107 ec83087_3744_1_52

@[reducible] noncomputable def ec83087_3744_1_210 :
    Nat :=
  ec83087_3744_1_189 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_211 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3744_1_167

@[reducible] noncomputable def ec83087_3744_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_180

@[reducible] noncomputable def ec83087_3744_1_213 :
    Nat :=
  Nat.mul (nat_lit 7) ec83087_3744_1_185

@[reducible] noncomputable def ec83087_3744_1_214 :
    Nat :=
  ec83087_3744_1_103 ec83087_3744_1_50

@[reducible] noncomputable def ec83087_3744_1_215 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_3744_1_162

@[reducible] noncomputable def ec83087_3744_1_216 :
    Nat :=
  ec83087_3744_1_144 ec83087_3744_1_19

@[reducible] noncomputable def ec83087_3744_1_217 :
    Nat :=
  ec83087_3744_1_106 ec83087_3744_1_42

@[reducible] noncomputable def ec83087_3744_1_218 :
    Nat :=
  ec83087_3744_1_186 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_219 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3744_1_171

@[reducible] noncomputable def ec83087_3744_1_220 :
    Nat :=
  Nat.mul (nat_lit 5865) ec83087_3744_1_155

@[reducible] noncomputable def ec83087_3744_1_221 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3744_1_166

@[reducible] noncomputable def ec83087_3744_1_222 :
    Nat :=
  ec83087_3744_1_111 ec83087_3744_1_50

@[reducible] noncomputable def ec83087_3744_1_223 :
    Nat :=
  Nat.mul (nat_lit 20493) ec83087_3744_1_167

@[reducible] noncomputable def ec83087_3744_1_224 :
    Nat :=
  ec83087_3744_1_99 ec83087_3744_1_44

@[reducible] noncomputable def ec83087_3744_1_225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec83087_3744_1_157

@[reducible] noncomputable def ec83087_3744_1_226 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_187 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec83087_3744_1_228 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3744_1_198

@[reducible] noncomputable def ec83087_3744_1_229 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3744_1_204

@[reducible] noncomputable def ec83087_3744_1_230 :
    Nat :=
  ec83087_3744_1_189 ec83087_3744_1_1

@[reducible] noncomputable def ec83087_3744_1_231 :
    Nat :=
  ec83087_3744_1_148 ec83087_3744_1_55

@[reducible] noncomputable def ec83087_3744_1_232 :
    Nat :=
  Nat.mul (nat_lit 2) ec83087_3744_1_210

@[reducible] noncomputable def ec83087_3744_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_202

@[reducible] noncomputable def ec83087_3744_1_234 :
    Nat :=
  Nat.add ec83087_3744_1_216 (nat_lit 0)

@[reducible] noncomputable def ec83087_3744_1_235 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3744_1_217

@[reducible] noncomputable def ec83087_3744_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_212

@[reducible] noncomputable def ec83087_3744_1_237 :
    Nat :=
  ec83087_3744_1_186 ec83087_3744_1_1

@[reducible] noncomputable def ec83087_3744_1_238 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_82 (ec83087_3744_1_72 p r) L

@[reducible] noncomputable def ec83087_3744_1_239 :
    Nat :=
  ec83087_3744_1_144 ec83087_3744_1_40

@[reducible] noncomputable def ec83087_3744_1_240 :
    Nat :=
  ec83087_3744_1_149 ec83087_3744_1_55

@[reducible] noncomputable def ec83087_3744_1_241 :
    Nat :=
  Nat.mul (nat_lit 12800) ec83087_3744_1_195

@[reducible] noncomputable def ec83087_3744_1_242 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_206

@[reducible] noncomputable def ec83087_3744_1_243 :
    Nat :=
  ec83087_3744_1_147 ec83087_3744_1_40

@[reducible] noncomputable def ec83087_3744_1_244 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3744_1_205

@[reducible] noncomputable def ec83087_3744_1_246 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4370077)) ec83087_3744_1_208

@[reducible] noncomputable def ec83087_3744_1_248 :
    Nat :=
  Nat.mul (nat_lit 64) ec83087_3744_1_243

@[reducible] noncomputable def ec83087_3744_1_249 :
    Nat :=
  ec83087_3744_1_147 ec83087_3744_1_76

@[reducible] noncomputable def ec83087_3744_1_250 :
    Nat :=
  ec83087_3744_1_148 ec83087_3744_1_84

@[reducible] noncomputable def ec83087_3744_1_251 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_238 p L r)

@[reducible] noncomputable def ec83087_3744_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_236

@[reducible] noncomputable def ec83087_3744_1_253 :
    Nat :=
  ec83087_3744_1_186 ec83087_3744_1_38

@[reducible] noncomputable def ec83087_3744_1_254 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3744_1_239

@[reducible] noncomputable def ec83087_3744_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_233

@[reducible] noncomputable def ec83087_3744_1_256 :
    Nat :=
  ec83087_3744_1_149 ec83087_3744_1_84

@[reducible] noncomputable def ec83087_3744_1_257 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec83087_3744_1_234

@[reducible] noncomputable def ec83087_3744_1_259 :
    Nat :=
  ec83087_3744_1_186 ec83087_3744_1_75

@[reducible] noncomputable def ec83087_3744_1_260 :
    Nat :=
  Nat.add ec83087_3744_1_183 ec83087_3744_1_71

@[reducible] noncomputable def ec83087_3744_1_261 :
    Nat :=
  Nat.mul (nat_lit 1280) ec83087_3744_1_250

@[reducible] noncomputable def ec83087_3744_1_262 :
    Nat :=
  Nat.add ec83087_3744_1_128 ec83087_3744_1_115

@[reducible] noncomputable def ec83087_3744_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_255

@[reducible] noncomputable def ec83087_3744_1_264 :
    Nat :=
  ec83087_3744_1_189 ec83087_3744_1_75

@[reducible] noncomputable def ec83087_3744_1_265 :
    Nat :=
  Nat.mul (nat_lit 64) ec83087_3744_1_249

@[reducible] noncomputable def ec83087_3744_1_266 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_226 p ec83087_3744_1_34

@[reducible] noncomputable def ec83087_3744_1_267 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_226 p ec83087_3744_1_48

@[reducible] noncomputable def ec83087_3744_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_252

@[reducible] noncomputable def ec83087_3744_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_3744_1_5 ec83087_3744_1_25 ec83087_3744_1_174

@[reducible] noncomputable def ec83087_3744_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_3744_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_3744_1_17 ec83087_3744_1_27 ec83087_3744_1_152

@[reducible] noncomputable def ec83087_3744_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_9) :=
  ec83087_3744_1_43 ec83087_3744_1_26 ec83087_3744_1_151

@[reducible] noncomputable def ec83087_3744_1_273 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_267 p)

@[reducible] noncomputable def ec83087_3744_1_274 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_266 p)

@[reducible] noncomputable def ec83087_3744_1_275 :
    Nat :=
  ec83087_3744_1_186 ec83087_3744_1_139

@[reducible] noncomputable def ec83087_3744_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_263

@[reducible] noncomputable def ec83087_3744_1_277 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec83087_3744_1_54 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec83087_3744_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_269

@[reducible] noncomputable def ec83087_3744_1_279 :
    Nat :=
  ec83087_3744_1_189 ec83087_3744_1_139

@[reducible] noncomputable def ec83087_3744_1_280 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_187 (ec83087_3744_1_41 p) ec83087_3744_1_53

@[reducible] noncomputable def ec83087_3744_1_281 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_187 (ec83087_3744_1_37 p) ec83087_3744_1_35

@[reducible] noncomputable def ec83087_3744_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3744_1_277

@[reducible] noncomputable def ec83087_3744_1_284 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3744_1_281 p)

@[reducible] noncomputable def ec83087_3744_1_285 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3744_1_277

@[reducible] noncomputable def ec83087_3744_1_286 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3744_1_280 p)

@[reducible] noncomputable def ec83087_3744_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec83087_3744_1_277

@[reducible] noncomputable def ec83087_3744_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_276

@[reducible] noncomputable def ec83087_3744_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3744_1_277

@[reducible] noncomputable def ec83087_3744_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_3744_1_277

@[reducible] noncomputable def ec83087_3744_1_292 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_9) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_43 ec83087_3744_1_59 (ec83087_3744_1_192 p)

@[reducible] noncomputable def ec83087_3744_1_293 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_3744_1_6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_3744_1_6 (ec83087_3744_1_88 p) ec83087_3744_1_164

@[reducible] noncomputable def ec83087_3744_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_278

@[reducible] noncomputable def ec83087_3744_1_295 :
    Nat :=
  Nat.add ec83087_3744_1_201 ec83087_3744_1_125

@[reducible] noncomputable def ec83087_3744_1_298 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_281 p)

@[reducible] noncomputable def ec83087_3744_1_299 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_280 p)

@[reducible] noncomputable def ec83087_3744_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_3744_1_19 ec83087_3744_1_109 ec83087_3744_1_168

@[reducible] noncomputable def ec83087_3744_1_301 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_284 p)

@[reducible] noncomputable def ec83087_3744_1_302 :
    Nat :=
  Nat.add ec83087_3744_1_182 ec83087_3744_1_221

@[reducible] noncomputable def ec83087_3744_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_294

@[reducible] noncomputable def ec83087_3744_1_304 :
    Nat :=
  Nat.add ec83087_3744_1_175 ec83087_3744_1_219

@[reducible] noncomputable def ec83087_3744_1_305 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_286 p)

@[reducible] noncomputable def ec83087_3744_1_306 :
    Nat :=
  Nat.add ec83087_3744_1_155 ec83087_3744_1_217

@[reducible] noncomputable def ec83087_3744_1_307 :
    Nat :=
  Nat.add ec83087_3744_1_161 ec83087_3744_1_200

@[reducible] noncomputable def ec83087_3744_1_308 :
    Nat :=
  Nat.add ec83087_3744_1_181 ec83087_3744_1_199

@[reducible] noncomputable def ec83087_3744_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_288

@[reducible] noncomputable def ec83087_3744_1_310 :
    Nat :=
  Nat.add ec83087_3744_1_159 ec83087_3744_1_224

@[reducible] noncomputable def ec83087_3744_1_311 :
    Nat :=
  ec83087_3744_1_21 ec83087_3744_1_295

@[reducible] noncomputable def ec83087_3744_1_312 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec83087_3744_1_299 p)

@[reducible] noncomputable def ec83087_3744_1_313 :
    Nat :=
  Nat.add ec83087_3744_1_179 ec83087_3744_1_241

@[reducible] noncomputable def ec83087_3744_1_314 :
    Nat :=
  Nat.add ec83087_3744_1_244 ec83087_3744_1_176

@[reducible] noncomputable def ec83087_3744_1_315 :
    Nat :=
  Nat.add ec83087_3744_1_207 ec83087_3744_1_214

@[reducible] noncomputable def ec83087_3744_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_303

@[reducible] noncomputable def ec83087_3744_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_309

@[reducible] noncomputable def ec83087_3744_1_318 :
    Nat :=
  ec83087_3744_1_4 ec83087_3744_1_310

@[reducible] noncomputable def ec83087_3744_1_319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec83087_3744_1_304

@[reducible] noncomputable def ec83087_3744_1_320 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec83087_3744_1_308

@[reducible] noncomputable def ec83087_3744_1_321 :
    Nat :=
  ec83087_3744_1_21 ec83087_3744_1_306

@[reducible] noncomputable def ec83087_3744_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_316

@[reducible] noncomputable def ec83087_3744_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_317

@[reducible] noncomputable def ec83087_3744_1_324 :
    Nat :=
  Nat.add ec83087_3744_1_211 ec83087_3744_1_242

@[reducible] noncomputable def ec83087_3744_1_325 :
    Nat :=
  Nat.add ec83087_3744_1_220 ec83087_3744_1_235

@[reducible] noncomputable def ec83087_3744_1_326 :
    Nat :=
  Nat.add ec83087_3744_1_215 ec83087_3744_1_229

@[reducible] noncomputable def ec83087_3744_1_328 :
    Nat :=
  ec83087_3744_1_21 ec83087_3744_1_315

@[reducible] noncomputable def ec83087_3744_1_329 :
    Nat :=
  ec83087_3744_1_12 ec83087_3744_1_313

@[reducible] noncomputable def ec83087_3744_1_330 :
    Nat :=
  ec83087_3744_1_7 ec83087_3744_1_314

@[reducible] noncomputable def ec83087_3744_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec83087_3744_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec83087_3744_1_33 ec83087_3744_1_28 ec83087_3744_1_271

@[reducible] noncomputable def ec83087_3744_1_333 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_82 ec83087_3744_1_268 (ec83087_3744_1_41 p)

@[reducible] noncomputable def ec83087_3744_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_323

@[reducible] noncomputable def ec83087_3744_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_3744_1_55 ec83087_3744_1_26 ec83087_3744_1_270

@[reducible] noncomputable def ec83087_3744_1_336 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_322

@[reducible] noncomputable def ec83087_3744_1_337 :
    Nat :=
  Nat.add ec83087_3744_1_254 ec83087_3744_1_213

@[reducible] noncomputable def ec83087_3744_1_338 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3744_1_109 ec83087_3744_1_287

@[reducible] noncomputable def ec83087_3744_1_339 :
    Nat :=
  ec83087_3744_1_4 ec83087_3744_1_326

@[reducible] noncomputable def ec83087_3744_1_340 :
    Nat :=
  ec83087_3744_1_7 ec83087_3744_1_324

@[reducible] noncomputable def ec83087_3744_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_336

@[reducible] noncomputable def ec83087_3744_1_342 :
    Nat :=
  Nat.add ec83087_3744_1_223 ec83087_3744_1_261

@[reducible] noncomputable def ec83087_3744_1_343 :
    Nat :=
  Nat.add ec83087_3744_1_230 ec83087_3744_1_253

@[reducible] noncomputable def ec83087_3744_1_344 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_333 p)

@[reducible] noncomputable def ec83087_3744_1_345 :
    Nat :=
  Nat.add ec83087_3744_1_203 ec83087_3744_1_265

@[reducible] noncomputable def ec83087_3744_1_346 :
    Nat :=
  Nat.add ec83087_3744_1_228 ec83087_3744_1_256

@[reducible] noncomputable def ec83087_3744_1_348 :
    Nat :=
  Nat.add ec83087_3744_1_218 ec83087_3744_1_259

@[reducible] noncomputable def ec83087_3744_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_334

@[reducible] noncomputable def ec83087_3744_1_351 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_344 p)

@[reducible] noncomputable def ec83087_3744_1_352 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Inv.inv Real Real.instInv (ec83087_3744_1_333 p)

@[reducible] noncomputable def ec83087_3744_1_353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec83087_3744_1_337

@[reducible] noncomputable def ec83087_3744_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_349

@[reducible] noncomputable def ec83087_3744_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_341

@[reducible] noncomputable def ec83087_3744_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354

@[reducible] noncomputable def ec83087_3744_1_357 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_352 p)

@[reducible] noncomputable def ec83087_3744_1_358 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354

@[reducible] noncomputable def ec83087_3744_1_359 :
    Nat :=
  ec83087_3744_1_12 ec83087_3744_1_345

@[reducible] noncomputable def ec83087_3744_1_361 :
    Nat :=
  ec83087_3744_1_4 ec83087_3744_1_342

@[reducible] noncomputable def ec83087_3744_1_362 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec83087_3744_1_333 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec83087_3744_1_363 :
    Nat :=
  ec83087_3744_1_356 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_3744_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_3744_1_13 ec83087_3744_1_277 ec83087_3744_1_178

@[reducible] noncomputable def ec83087_3744_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_3744_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_3744_1_10 ec83087_3744_1_277 ec83087_3744_1_158

@[reducible] noncomputable def ec83087_3744_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec83087_3744_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec83087_3744_1_20 ec83087_3744_1_277 ec83087_3744_1_154

@[reducible] noncomputable def ec83087_3744_1_367 :
    Nat :=
  ec83087_3744_1_358 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_368 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_355

@[reducible] noncomputable def ec83087_3744_1_369 :
    Nat :=
  Nat.add ec83087_3744_1_232 ec83087_3744_1_275

@[reducible] noncomputable def ec83087_3744_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3744_1_360

@[reducible] noncomputable def ec83087_3744_1_372 :
    Nat :=
  Nat.mul (nat_lit 69) ec83087_3744_1_367

@[reducible] noncomputable def ec83087_3744_1_373 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_363

@[reducible] noncomputable def ec83087_3744_1_374 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_0

@[reducible] noncomputable def ec83087_3744_1_375 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_368

@[reducible] noncomputable def ec83087_3744_1_376 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_0

@[reducible] noncomputable def ec83087_3744_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332

@[reducible] noncomputable def ec83087_3744_1_380 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375

@[reducible] noncomputable def ec83087_3744_1_381 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375

@[reducible] noncomputable def ec83087_3744_1_384 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3744_1_371

@[reducible] noncomputable def ec83087_3744_1_385 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_22 L) (ec83087_3744_1_357 p)

@[reducible] noncomputable def ec83087_3744_1_386 :
    Nat :=
  Nat.add ec83087_3744_1_264 ec83087_3744_1_279

@[reducible] noncomputable def ec83087_3744_1_387 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) L (ec83087_3744_1_333 p)

@[reducible] noncomputable def ec83087_3744_1_388 :
    Nat :=
  ec83087_3744_1_380 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_390 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_36

@[reducible] noncomputable def ec83087_3744_1_391 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) (nat_lit 1) (ec83087_3744_1_357 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764028385134178610708480))

@[reducible] noncomputable def ec83087_3744_1_393 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_36

@[reducible] noncomputable def ec83087_3744_1_395 :
    Nat :=
  ec83087_3744_1_381 (nat_lit 1)

@[reducible] noncomputable def ec83087_3744_1_396 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_82 L (ec83087_3744_1_352 p)

@[reducible] noncomputable def ec83087_3744_1_397 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 155456)) ec83087_3744_1_373

@[reducible] noncomputable def ec83087_3744_1_398 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_14

@[reducible] noncomputable def ec83087_3744_1_399 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_14

@[reducible] noncomputable def ec83087_3744_1_400 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_393

@[reducible] noncomputable def ec83087_3744_1_401 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_87

@[reducible] noncomputable def ec83087_3744_1_402 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_87

@[reducible] noncomputable def ec83087_3744_1_404 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_3744_1_396 p L)

@[reducible] noncomputable def ec83087_3744_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366

@[reducible] noncomputable def ec83087_3744_1_408 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_396 p L)

@[reducible] noncomputable def ec83087_3744_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec83087_3744_1_84) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec83087_3744_1_84 ec83087_3744_1_27 ec83087_3744_1_335

@[reducible] noncomputable def ec83087_3744_1_410 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @Neg.neg Real Real.instNeg (ec83087_3744_1_387 p L)

@[reducible] noncomputable def ec83087_3744_1_411 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec83087_3744_1_399

@[reducible] noncomputable def ec83087_3744_1_412 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_140

@[reducible] noncomputable def ec83087_3744_1_413 :
    Nat :=
  Nat.mul (nat_lit 594) ec83087_3744_1_401

@[reducible] noncomputable def ec83087_3744_1_414 :
    Nat :=
  Nat.mul (nat_lit 1) ec83087_3744_1_402

@[reducible] noncomputable def ec83087_3744_1_415 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_47

@[reducible] noncomputable def ec83087_3744_1_416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_42 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec83087_3744_1_42 ec83087_3744_1_371

@[reducible] noncomputable def ec83087_3744_1_417 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_47

@[reducible] noncomputable def ec83087_3744_1_418 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec83087_3744_1_398

@[reducible] noncomputable def ec83087_3744_1_420 :
    Nat :=
  Nat.mul (nat_lit 70) ec83087_3744_1_399

@[reducible] noncomputable def ec83087_3744_1_421 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_402

@[reducible] noncomputable def ec83087_3744_1_422 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_140

@[reducible] noncomputable def ec83087_3744_1_424 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3744_1_399

@[reducible] noncomputable def ec83087_3744_1_425 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec83087_3744_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec83087_3744_1_11 (ec83087_3744_1_41 p) (ec83087_3744_1_362 p)

@[reducible] noncomputable def ec83087_3744_1_426 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_400

@[reducible] noncomputable def ec83087_3744_1_427 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_85

@[reducible] noncomputable def ec83087_3744_1_428 :
    Nat :=
  Nat.mul (nat_lit 20) ec83087_3744_1_415

@[reducible] noncomputable def ec83087_3744_1_429 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec83087_3744_1_396 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec83087_3744_1_430 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_417

@[reducible] noncomputable def ec83087_3744_1_431 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_150

@[reducible] noncomputable def ec83087_3744_1_432 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_85

@[reducible] noncomputable def ec83087_3744_1_433 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_150

@[reducible] noncomputable def ec83087_3744_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec83087_3744_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec83087_3744_1_44 ec83087_3744_1_25 ec83087_3744_1_365

@[reducible] noncomputable def ec83087_3744_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19014759003423441004002154739446448127)) ec83087_3744_1_424

@[reducible] noncomputable def ec83087_3744_1_436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec83087_3744_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec83087_3744_1_52 ec83087_3744_1_28 ec83087_3744_1_364

@[reducible] noncomputable def ec83087_3744_1_437 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_127

@[reducible] noncomputable def ec83087_3744_1_438 :
    Nat :=
  Nat.mul (nat_lit 100) ec83087_3744_1_432

@[reducible] noncomputable def ec83087_3744_1_439 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_202

@[reducible] noncomputable def ec83087_3744_1_440 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_127

@[reducible] noncomputable def ec83087_3744_1_441 :
    Nat :=
  Nat.add ec83087_3744_1_346 ec83087_3744_1_231

@[reducible] noncomputable def ec83087_3744_1_442 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_202

@[reducible] noncomputable def ec83087_3744_1_443 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3744_1_439

@[reducible] noncomputable def ec83087_3744_1_444 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_3744_1_439

@[reducible] noncomputable def ec83087_3744_1_445 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_233

@[reducible] noncomputable def ec83087_3744_1_446 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_180

@[reducible] noncomputable def ec83087_3744_1_447 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_233

@[reducible] noncomputable def ec83087_3744_1_448 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_180

@[reducible] noncomputable def ec83087_3744_1_449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_3744_1_40 ec83087_3744_1_277 ec83087_3744_1_300

@[reducible] noncomputable def ec83087_3744_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec83087_3744_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172

@[reducible] noncomputable def ec83087_3744_1_451 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_14 ec83087_3744_1_59 (ec83087_3744_1_391 p)

@[reducible] noncomputable def ec83087_3744_1_452 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_0 (ec83087_3744_1_357 p) ec83087_3744_1_177

@[reducible] noncomputable def ec83087_3744_1_453 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec83087_3744_1_441

@[reducible] noncomputable def ec83087_3744_1_457 :
    Nat :=
  Nat.add ec83087_3744_1_359 ec83087_3744_1_246

@[reducible] noncomputable def ec83087_3744_1_458 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_212

@[reducible] noncomputable def ec83087_3744_1_459 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)

@[reducible] noncomputable def ec83087_3744_1_460 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_212

@[reducible] noncomputable def ec83087_3744_1_461 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_255

@[reducible] noncomputable def ec83087_3744_1_462 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_255

@[reducible] noncomputable def ec83087_3744_1_463 :
    Nat :=
  Nat.add ec83087_3744_1_257 ec83087_3744_1_353

@[reducible] noncomputable def ec83087_3744_1_464 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) ec83087_3744_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) ec83087_3744_1_50 (ec83087_3744_1_299 p) (ec83087_3744_1_293 p)

@[reducible] noncomputable def ec83087_3744_1_466 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_236

@[reducible] noncomputable def ec83087_3744_1_467 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_263

@[reducible] noncomputable def ec83087_3744_1_468 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_236

@[reducible] noncomputable def ec83087_3744_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409

@[reducible] noncomputable def ec83087_3744_1_471 :
    Nat :=
  Nat.mul (nat_lit 3) ec83087_3744_1_458

@[reducible] noncomputable def ec83087_3744_1_473 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_263

@[reducible] noncomputable def ec83087_3744_1_484 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_252

@[reducible] noncomputable def ec83087_3744_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436

@[reducible] noncomputable def ec83087_3744_1_489 :
    Nat :=
  Nat.add ec83087_3744_1_386 ec83087_3744_1_237

@[reducible] noncomputable def ec83087_3744_1_490 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_276

@[reducible] noncomputable def ec83087_3744_1_493 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_276

@[reducible] noncomputable def ec83087_3744_1_494 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_252

@[reducible] noncomputable def ec83087_3744_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434

@[reducible] noncomputable def ec83087_3744_1_502 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_288

@[reducible] noncomputable def ec83087_3744_1_504 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_269

@[reducible] noncomputable def ec83087_3744_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

@[reducible] noncomputable def ec83087_3744_1_506 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_269

@[reducible] noncomputable def ec83087_3744_1_507 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_288

@[reducible] noncomputable def ec83087_3744_1_509 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_278

@[reducible] noncomputable def ec83087_3744_1_510 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3744_1_506

@[reducible] noncomputable def ec83087_3744_1_511 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_278

@[reducible] noncomputable def ec83087_3744_1_512 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_309

@[reducible] noncomputable def ec83087_3744_1_513 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_309

@[reducible] noncomputable def ec83087_3744_1_514 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_47 (ec83087_3744_1_29 p) (ec83087_3744_1_451 p)

@[reducible] noncomputable def ec83087_3744_1_517 :
    Nat :=
  Nat.mul (nat_lit 300) ec83087_3744_1_511

@[reducible] noncomputable def ec83087_3744_1_518 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_294

@[reducible] noncomputable def ec83087_3744_1_519 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)

@[reducible] noncomputable def ec83087_3744_1_522 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_317

@[reducible] noncomputable def ec83087_3744_1_523 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_294

@[reducible] noncomputable def ec83087_3744_1_527 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_303

@[reducible] noncomputable def ec83087_3744_1_528 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_303

@[reducible] noncomputable def ec83087_3744_1_529 :
    Nat :=
  Nat.mul (nat_lit 65536) ec83087_3744_1_518

@[reducible] noncomputable def ec83087_3744_1_530 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_323

@[reducible] noncomputable def ec83087_3744_1_531 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_42) :=
  ec83087_3744_1_416 ec83087_3744_1_272

@[reducible] noncomputable def ec83087_3744_1_532 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_323

@[reducible] noncomputable def ec83087_3744_1_533 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_3744_1_410 p L) (ec83087_3744_1_238 p L r)

@[reducible] noncomputable def ec83087_3744_1_534 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_36 ec83087_3744_1_109 (ec83087_3744_1_452 p)

@[reducible] noncomputable def ec83087_3744_1_535 :
    Nat :=
  Nat.mul (nat_lit 256) ec83087_3744_1_532

@[reducible] noncomputable def ec83087_3744_1_537 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_334

@[reducible] noncomputable def ec83087_3744_1_538 :
    Nat :=
  Nat.mul (nat_lit 10000) ec83087_3744_1_528

@[reducible] noncomputable def ec83087_3744_1_539 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_316

@[reducible] noncomputable def ec83087_3744_1_540 :
    Nat :=
  Nat.mul (nat_lit 10) ec83087_3744_1_530

@[reducible] noncomputable def ec83087_3744_1_541 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_316

@[reducible] noncomputable def ec83087_3744_1_542 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_334

@[reducible] noncomputable def ec83087_3744_1_543 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec83087_3744_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_416 (ec83087_3744_1_292 p)

@[reducible] noncomputable def ec83087_3744_1_544 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_408 p L) ec83087_3744_1_290

@[reducible] noncomputable def ec83087_3744_1_545 :
    Nat :=
  ec83087_3744_1_356 ec83087_3744_1_349

@[reducible] noncomputable def ec83087_3744_1_546 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_322

@[reducible] noncomputable def ec83087_3744_1_547 :
    Nat :=
  ec83087_3744_1_358 ec83087_3744_1_349

@[reducible] noncomputable def ec83087_3744_1_548 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_322

@[reducible] noncomputable def ec83087_3744_1_550 :
    Nat :=
  Nat.add ec83087_3744_1_348 ec83087_3744_1_369

@[reducible] noncomputable def ec83087_3744_1_551 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_336

@[reducible] noncomputable def ec83087_3744_1_552 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_336

@[reducible] noncomputable def ec83087_3744_1_553 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_341

@[reducible] noncomputable def ec83087_3744_1_554 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_341

@[reducible] noncomputable def ec83087_3744_1_560 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec83087_3744_1_120 ec83087_3744_1_531

@[reducible] noncomputable def ec83087_3744_1_561 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_355

@[reducible] noncomputable def ec83087_3744_1_563 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_355

@[reducible] noncomputable def ec83087_3744_1_565 :
    Nat :=
  ec83087_3744_1_380 ec83087_3744_1_368

@[reducible] noncomputable def ec83087_3744_1_566 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_120 (ec83087_3744_1_543 p)

@[reducible] noncomputable def ec83087_3744_1_568 :
    Nat :=
  ec83087_3744_1_381 ec83087_3744_1_368

@[reducible] noncomputable def ec83087_3744_1_574 :
    Nat :=
  Nat.add ec83087_3744_1_372 ec83087_3744_1_421

@[reducible] noncomputable def ec83087_3744_1_575 :
    Nat :=
  Nat.add ec83087_3744_1_376 ec83087_3744_1_412

@[reducible] noncomputable def ec83087_3744_1_576 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) ec83087_3744_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) ec83087_3744_1_76 (ec83087_3744_1_299 p) ec83087_3744_1_449

@[reducible] noncomputable def ec83087_3744_1_577 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2252)) ec83087_3744_1_574

@[reducible] noncomputable def ec83087_3744_1_578 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_575

@[reducible] noncomputable def ec83087_3744_1_579 :
    Nat :=
  Nat.add ec83087_3744_1_361 ec83087_3744_1_453

@[reducible] noncomputable def ec83087_3744_1_581 :
    Nat :=
  Nat.add ec83087_3744_1_343 ec83087_3744_1_489

@[reducible] noncomputable def ec83087_3744_1_582 :
    Nat :=
  Nat.add ec83087_3744_1_440 ec83087_3744_1_395

@[reducible] noncomputable def ec83087_3744_1_583 :
    Nat :=
  Nat.add ec83087_3744_1_401 ec83087_3744_1_442

@[reducible] noncomputable def ec83087_3744_1_584 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_85 ec83087_3744_1_277 (ec83087_3744_1_514 p)

@[reducible] noncomputable def ec83087_3744_1_585 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_582

@[reducible] noncomputable def ec83087_3744_1_586 :
    Nat :=
  Nat.add ec83087_3744_1_438 ec83087_3744_1_420

@[reducible] noncomputable def ec83087_3744_1_589 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)

@[reducible] noncomputable def ec83087_3744_1_592 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 83199)) ec83087_3744_1_583

@[reducible] noncomputable def ec83087_3744_1_594 :
    Nat :=
  Nat.add ec83087_3744_1_390 ec83087_3744_1_473

@[reducible] noncomputable def ec83087_3744_1_596 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_87 ec83087_3744_1_277 (ec83087_3744_1_534 p)

@[reducible] noncomputable def ec83087_3744_1_600 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823)) ec83087_3744_1_586

@[reducible] noncomputable def ec83087_3744_1_601 :
    Nat :=
  Nat.add ec83087_3744_1_444 ec83087_3744_1_433

@[reducible] noncomputable def ec83087_3744_1_602 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_594

@[reducible] noncomputable def ec83087_3744_1_603 :
    Nat :=
  Nat.add ec83087_3744_1_461 ec83087_3744_1_431

@[reducible] noncomputable def ec83087_3744_1_604 :
    Nat :=
  Nat.add ec83087_3744_1_460 ec83087_3744_1_427

@[reducible] noncomputable def ec83087_3744_1_605 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_601

@[reducible] noncomputable def ec83087_3744_1_606 :
    Nat :=
  Nat.add ec83087_3744_1_430 ec83087_3744_1_466

@[reducible] noncomputable def ec83087_3744_1_607 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399)) ec83087_3744_1_604

@[reducible] noncomputable def ec83087_3744_1_608 :
    Nat :=
  Nat.add ec83087_3744_1_494 ec83087_3744_1_428

@[reducible] noncomputable def ec83087_3744_1_609 :
    Nat :=
  Nat.add ec83087_3744_1_445 ec83087_3744_1_462

@[reducible] noncomputable def ec83087_3744_1_610 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_606

@[reducible] noncomputable def ec83087_3744_1_611 :
    Nat :=
  Nat.add ec83087_3744_1_446 ec83087_3744_1_471

@[reducible] noncomputable def ec83087_3744_1_612 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_609

@[reducible] noncomputable def ec83087_3744_1_613 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_608

@[reducible] noncomputable def ec83087_3744_1_615 :
    Nat :=
  Nat.add ec83087_3744_1_490 ec83087_3744_1_447

@[reducible] noncomputable def ec83087_3744_1_616 :
    Nat :=
  Nat.add ec83087_3744_1_545 ec83087_3744_1_374

@[reducible] noncomputable def ec83087_3744_1_617 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_611

@[reducible] noncomputable def ec83087_3744_1_618 :
    Nat :=
  Nat.add ec83087_3744_1_546 ec83087_3744_1_388

@[reducible] noncomputable def ec83087_3744_1_619 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_615

@[reducible] noncomputable def ec83087_3744_1_620 :
    Nat :=
  Nat.add ec83087_3744_1_413 ec83087_3744_1_535

@[reducible] noncomputable def ec83087_3744_1_621 :
    Nat :=
  Nat.add ec83087_3744_1_509 ec83087_3744_1_448

@[reducible] noncomputable def ec83087_3744_1_622 :
    Nat :=
  Nat.add ec83087_3744_1_443 ec83087_3744_1_512

@[reducible] noncomputable def ec83087_3744_1_623 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec83087_3744_1_620

@[reducible] noncomputable def ec83087_3744_1_624 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_3744_1_1 (ec83087_3744_1_533 p L r) (ec83087_3744_1_429 p L)

@[reducible] noncomputable def ec83087_3744_1_625 :
    Nat :=
  Nat.add ec83087_3744_1_418 ec83087_3744_1_554

@[reducible] noncomputable def ec83087_3744_1_626 :
    Nat :=
  Nat.add ec83087_3744_1_554 ec83087_3744_1_411

@[reducible] noncomputable def ec83087_3744_1_627 :
    Nat :=
  Nat.add ec83087_3744_1_563 ec83087_3744_1_415

@[reducible] noncomputable def ec83087_3744_1_628 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1030792151039999998)) ec83087_3744_1_625

@[reducible] noncomputable def ec83087_3744_1_629 :
    Nat :=
  Nat.add ec83087_3744_1_467 ec83087_3744_1_542

@[reducible] noncomputable def ec83087_3744_1_631 :
    Nat :=
  Nat.add ec83087_3744_1_568 ec83087_3744_1_411

@[reducible] noncomputable def ec83087_3744_1_632 :
    Nat :=
  Nat.add ec83087_3744_1_517 ec83087_3744_1_504

@[reducible] noncomputable def ec83087_3744_1_633 :
    Nat :=
  ec83087_3744_1_8 ec83087_3744_1_627

@[reducible] noncomputable def ec83087_3744_1_634 :
    Nat :=
  Nat.add ec83087_3744_1_468 ec83087_3744_1_548

@[reducible] noncomputable def ec83087_3744_1_635 :
    Nat :=
  Nat.add ec83087_3744_1_539 ec83087_3744_1_484

@[reducible] noncomputable def ec83087_3744_1_636 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_629

@[reducible] noncomputable def ec83087_3744_1_637 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec83087_3744_1_632

@[reducible] noncomputable def ec83087_3744_1_638 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_634

@[reducible] noncomputable def ec83087_3744_1_639 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_635

@[reducible] noncomputable def ec83087_3744_1_640 :
    Nat :=
  Nat.add ec83087_3744_1_540 ec83087_3744_1_513

@[reducible] noncomputable def ec83087_3744_1_641 :
    Nat :=
  Nat.add ec83087_3744_1_538 ec83087_3744_1_523

@[reducible] noncomputable def ec83087_3744_1_642 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_640

@[reducible] noncomputable def ec83087_3744_1_643 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 103079215103999)) ec83087_3744_1_641

@[reducible] noncomputable def ec83087_3744_1_644 :
    Nat :=
  Nat.add ec83087_3744_1_426 ec83087_3744_1_577

@[reducible] noncomputable def ec83087_3744_1_645 :
    Nat :=
  Nat.add ec83087_3744_1_551 ec83087_3744_1_527

@[reducible] noncomputable def ec83087_3744_1_646 :
    Nat :=
  Nat.add ec83087_3744_1_537 ec83087_3744_1_547

@[reducible] noncomputable def ec83087_3744_1_647 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_127 (ec83087_3744_1_344 p) (ec83087_3744_1_584 p)

@[reducible] noncomputable def ec83087_3744_1_648 :
    Nat :=
  ec83087_3744_1_16 ec83087_3744_1_645

@[reducible] noncomputable def ec83087_3744_1_649 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_140 (ec83087_3744_1_344 p) (ec83087_3744_1_596 p)

@[reducible] noncomputable def ec83087_3744_1_650 :
    Nat :=
  Nat.add ec83087_3744_1_602 ec83087_3744_1_397

@[reducible] noncomputable def ec83087_3744_1_651 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_3744_1_38 (ec83087_3744_1_266 p) (ec83087_3744_1_624 p L r)

@[reducible] noncomputable def ec83087_3744_1_652 :
    Nat :=
  Nat.add ec83087_3744_1_553 ec83087_3744_1_552

@[reducible] noncomputable def ec83087_3744_1_653 :
    Nat :=
  Nat.add ec83087_3744_1_603 ec83087_3744_1_422

@[reducible] noncomputable def ec83087_3744_1_654 :
    Nat :=
  ec83087_3744_1_16 ec83087_3744_1_652

@[reducible] noncomputable def ec83087_3744_1_656 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_653

@[reducible] noncomputable def ec83087_3744_1_658 :
    Nat :=
  Nat.add ec83087_3744_1_565 ec83087_3744_1_561

@[reducible] noncomputable def ec83087_3744_1_659 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_180 ec83087_3744_1_32 (ec83087_3744_1_647 p)

@[reducible] noncomputable def ec83087_3744_1_660 :
    Nat :=
  ec83087_3744_1_8 ec83087_3744_1_658

@[reducible] noncomputable def ec83087_3744_1_661 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_150 ec83087_3744_1_32 (ec83087_3744_1_649 p)

@[reducible] noncomputable def ec83087_3744_1_664 :
    Nat :=
  Nat.add ec83087_3744_1_437 ec83087_3744_1_621

@[reducible] noncomputable def ec83087_3744_1_665 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_664

@[reducible] noncomputable def ec83087_3744_1_668 :
    Nat :=
  Nat.add ec83087_3744_1_502 ec83087_3744_1_616

@[reducible] noncomputable def ec83087_3744_1_669 :
    Nat :=
  Nat.add ec83087_3744_1_622 ec83087_3744_1_493

@[reducible] noncomputable def ec83087_3744_1_670 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_668

@[reducible] noncomputable def ec83087_3744_1_671 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_212 ec83087_3744_1_25 (ec83087_3744_1_659 p)

@[reducible] noncomputable def ec83087_3744_1_672 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_669

@[reducible] noncomputable def ec83087_3744_1_673 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_202 ec83087_3744_1_25 (ec83087_3744_1_661 p)

@[reducible] noncomputable def ec83087_3744_1_674 :
    Nat :=
  Nat.add ec83087_3744_1_639 ec83087_3744_1_435

@[reducible] noncomputable def ec83087_3744_1_676 :
    Nat :=
  Nat.add ec83087_3744_1_618 ec83087_3744_1_541

@[reducible] noncomputable def ec83087_3744_1_677 :
    Nat :=
  Nat.add ec83087_3744_1_510 ec83087_3744_1_626

@[reducible] noncomputable def ec83087_3744_1_678 :
    Nat :=
  ec83087_3744_1_3 ec83087_3744_1_676

@[reducible] noncomputable def ec83087_3744_1_680 :
    Nat :=
  Nat.add ec83087_3744_1_529 ec83087_3744_1_631

@[reducible] noncomputable def ec83087_3744_1_681 :
    Nat :=
  Nat.add ec83087_3744_1_578 ec83087_3744_1_605

@[reducible] noncomputable def ec83087_3744_1_682 :
    Nat :=
  ec83087_3744_1_8 ec83087_3744_1_680

@[reducible] noncomputable def ec83087_3744_1_683 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_75) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_3744_1_75 (ec83087_3744_1_410 p L) (ec83087_3744_1_651 p L r)

@[reducible] noncomputable def ec83087_3744_1_684 :
    Nat :=
  Nat.add ec83087_3744_1_646 ec83087_3744_1_522

@[reducible] noncomputable def ec83087_3744_1_685 :
    Nat :=
  ec83087_3744_1_23 ec83087_3744_1_684

@[reducible] noncomputable def ec83087_3744_1_686 :
    Nat :=
  Nat.add ec83087_3744_1_592 ec83087_3744_1_619

@[reducible] noncomputable def ec83087_3744_1_687 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_236 (ec83087_3744_1_273 p) (ec83087_3744_1_671 p)

@[reducible] noncomputable def ec83087_3744_1_689 :
    Nat :=
  Nat.add ec83087_3744_1_610 ec83087_3744_1_613

@[reducible] noncomputable def ec83087_3744_1_690 :
    Nat :=
  Nat.add ec83087_3744_1_617 ec83087_3744_1_607

@[reducible] noncomputable def ec83087_3744_1_692 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec83087_3744_1_139 (ec83087_3744_1_238 p L r) (ec83087_3744_1_683 p L r)

@[reducible] noncomputable def ec83087_3744_1_693 :
    Nat :=
  Nat.add ec83087_3744_1_623 ec83087_3744_1_612

@[reducible] noncomputable def ec83087_3744_1_694 :
    Nat :=
  Nat.add ec83087_3744_1_643 ec83087_3744_1_585

@[reducible] noncomputable def ec83087_3744_1_695 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_233 ec83087_3744_1_371 (ec83087_3744_1_673 p)

@[reducible] noncomputable def ec83087_3744_1_699 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)

@[reducible] noncomputable def ec83087_3744_1_705 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_252 (ec83087_3744_1_274 p) (ec83087_3744_1_687 p)

@[reducible] noncomputable def ec83087_3744_1_708 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_255 (ec83087_3744_1_88 p) (ec83087_3744_1_695 p)

@[reducible] noncomputable def ec83087_3744_1_711 :
    Nat :=
  Nat.add ec83087_3744_1_636 ec83087_3744_1_656

@[reducible] noncomputable def ec83087_3744_1_712 :
    Nat :=
  Nat.add ec83087_3744_1_650 ec83087_3744_1_644

@[reducible] noncomputable def ec83087_3744_1_713 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_263 ec83087_3744_1_145 (ec83087_3744_1_708 p)

@[reducible] noncomputable def ec83087_3744_1_714 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_269 (ec83087_3744_1_299 p) (ec83087_3744_1_705 p)

@[reducible] noncomputable def ec83087_3744_1_716 :
    Nat :=
  Nat.add ec83087_3744_1_678 ec83087_3744_1_628

@[reducible] noncomputable def ec83087_3744_1_717 :
    Nat :=
  Nat.add ec83087_3744_1_654 ec83087_3744_1_660

@[reducible] noncomputable def ec83087_3744_1_718 :
    Nat :=
  Nat.add ec83087_3744_1_633 ec83087_3744_1_677

@[reducible] noncomputable def ec83087_3744_1_719 :
    Nat :=
  Nat.add ec83087_3744_1_672 ec83087_3744_1_642

@[reducible] noncomputable def ec83087_3744_1_721 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_276) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_276 ec83087_3744_1_26 (ec83087_3744_1_713 p)

@[reducible] noncomputable def ec83087_3744_1_723 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_278 (ec83087_3744_1_88 p) (ec83087_3744_1_714 p)

@[reducible] noncomputable def ec83087_3744_1_724 :
    Nat :=
  Nat.add ec83087_3744_1_637 ec83087_3744_1_694

@[reducible] noncomputable def ec83087_3744_1_725 :
    Nat :=
  Nat.add ec83087_3744_1_682 ec83087_3744_1_665

@[reducible] noncomputable def ec83087_3744_1_727 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_294 (ec83087_3744_1_298 p) (ec83087_3744_1_723 p)

@[reducible] noncomputable def ec83087_3744_1_728 :
    Nat :=
  Nat.add ec83087_3744_1_685 ec83087_3744_1_670

@[reducible] noncomputable def ec83087_3744_1_729 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_288) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_288 (ec83087_3744_1_408 p L) (ec83087_3744_1_721 p)

@[reducible] noncomputable def ec83087_3744_1_730 :
    Nat :=
  Nat.add ec83087_3744_1_681 ec83087_3744_1_686

@[reducible] noncomputable def ec83087_3744_1_731 :
    Nat :=
  Nat.add ec83087_3744_1_600 ec83087_3744_1_717

@[reducible] noncomputable def ec83087_3744_1_732 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_303 (ec83087_3744_1_77 p) (ec83087_3744_1_727 p)

@[reducible] noncomputable def ec83087_3744_1_733 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_309) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_309 ec83087_3744_1_27 (ec83087_3744_1_729 p L)

@[reducible] noncomputable def ec83087_3744_1_735 :
    Nat :=
  Nat.add ec83087_3744_1_638 ec83087_3744_1_716

@[reducible] noncomputable def ec83087_3744_1_736 :
    Nat :=
  Nat.add ec83087_3744_1_648 ec83087_3744_1_718

@[reducible] noncomputable def ec83087_3744_1_737 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_317) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_317 (ec83087_3744_1_251 p L r) (ec83087_3744_1_733 p L)

@[reducible] noncomputable def ec83087_3744_1_738 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_316) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_316 (ec83087_3744_1_408 p L) (ec83087_3744_1_732 p)

@[reducible] noncomputable def ec83087_3744_1_739 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_323 ec83087_3744_1_28 (ec83087_3744_1_737 p L r)

@[reducible] noncomputable def ec83087_3744_1_740 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_322) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_322 (ec83087_3744_1_22 L) (ec83087_3744_1_738 p L)

@[reducible] noncomputable def ec83087_3744_1_741 :
    Nat :=
  Nat.add ec83087_3744_1_719 ec83087_3744_1_693

@[reducible] noncomputable def ec83087_3744_1_743 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_334 (ec83087_3744_1_124 p r) (ec83087_3744_1_739 p L r)

@[reducible] noncomputable def ec83087_3744_1_744 :
    Nat :=
  Nat.add ec83087_3744_1_689 ec83087_3744_1_724

@[reducible] noncomputable def ec83087_3744_1_745 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_336) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_336 (ec83087_3744_1_305 p) (ec83087_3744_1_740 p L)

@[reducible] noncomputable def ec83087_3744_1_746 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) ec83087_3744_1_349) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) ec83087_3744_1_349 (ec83087_3744_1_22 L) (ec83087_3744_1_743 p L r)

@[reducible] noncomputable def ec83087_3744_1_747 :
    Nat :=
  Nat.add ec83087_3744_1_674 ec83087_3744_1_731

@[reducible] noncomputable def ec83087_3744_1_748 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)

@[reducible] noncomputable def ec83087_3744_1_764 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_341) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_341 (ec83087_3744_1_280 p) (ec83087_3744_1_745 p L)

@[reducible] noncomputable def ec83087_3744_1_766 :
    Nat :=
  Nat.add ec83087_3744_1_711 ec83087_3744_1_728

@[reducible] noncomputable def ec83087_3744_1_767 :
    Nat :=
  Nat.add ec83087_3744_1_690 ec83087_3744_1_736

@[reducible] noncomputable def ec83087_3744_1_770 :
    Nat :=
  Nat.add ec83087_3744_1_712 ec83087_3744_1_730

@[reducible] noncomputable def ec83087_3744_1_771 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_355) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_355 (ec83087_3744_1_301 p) (ec83087_3744_1_764 p L)

@[reducible] noncomputable def ec83087_3744_1_773 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_368 (ec83087_3744_1_281 p) (ec83087_3744_1_771 p L)

@[reducible] noncomputable def ec83087_3744_1_774 :
    Nat :=
  Nat.add ec83087_3744_1_725 ec83087_3744_1_735

@[reducible] noncomputable def ec83087_3744_1_775 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)

@[reducible] noncomputable def ec83087_3744_1_791 :
    Nat :=
  Nat.add ec83087_3744_1_747 ec83087_3744_1_744

@[reducible] noncomputable def ec83087_3744_1_792 :
    Nat :=
  Nat.add ec83087_3744_1_741 ec83087_3744_1_766

@[reducible] noncomputable def ec83087_3744_1_793 :
    Nat :=
  Nat.add ec83087_3744_1_767 ec83087_3744_1_774

@[reducible] noncomputable def ec83087_3744_1_1128 :
    OAI.NumberTheory.ABC.Effective.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_429 p L

@[reducible] noncomputable def ec83087_3744_1_1129 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_410 p L

@[reducible] noncomputable def ec83087_3744_1_1130 :
    OAI.NumberTheory.ABC.Effective.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_396 p L

@[reducible] noncomputable def ec83087_3744_1_1135 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_238 p L r

@[reducible] noncomputable def ec83087_3744_1_1136 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec83087_3744_1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_624 p L r

@[reducible] noncomputable def ec83087_3744_1_1138 :
    (p : OAI.NumberTheory.ABC.Effective.Params) → Real → OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p) → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_533 p L r

@[reducible] noncomputable def ec83087_3808_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_11 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L

@[reducible] noncomputable def ec83087_3808_1_17 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec83087_3808_1_20 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_6 (OAI.NumberTheory.ABC.Effective.Params.k p)

@[reducible] noncomputable def ec83087_3808_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec83087_3808_1_9

@[reducible] noncomputable def ec83087_3808_1_26 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_6 (OAI.NumberTheory.ABC.Effective.Params.s p)

@[reducible] noncomputable def ec83087_3808_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_1

@[reducible] noncomputable def ec83087_3808_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3808_1_23

@[reducible] noncomputable def ec83087_3808_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3808_1_23

@[reducible] noncomputable def ec83087_3808_1_38 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_26 p)

@[reducible] noncomputable def ec83087_3808_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_28

@[reducible] noncomputable def ec83087_3808_1_41 :
    Nat :=
  ec83087_3808_1_33 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_42 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_20 p)

@[reducible] noncomputable def ec83087_3808_1_43 :
    Nat :=
  ec83087_3808_1_34 (nat_lit 1)

@[reducible] noncomputable def ec83087_3808_1_45 :
    Nat :=
  Nat.add (nat_lit 0) ec83087_3808_1_41

@[reducible] noncomputable def ec83087_3808_1_46 :
    Nat :=
  Nat.mul (nat_lit 8) ec83087_3808_1_43

@[reducible] noncomputable def ec83087_3808_1_47 :
    Nat :=
  ec83087_3808_1_34 ec83087_3808_1_9

@[reducible] noncomputable def ec83087_3808_1_51 :
    Nat :=
  ec83087_3808_1_33 ec83087_3808_1_9

@[reducible] noncomputable def ec83087_3808_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_40

@[reducible] noncomputable def ec83087_3808_1_54 :
    OAI.NumberTheory.ABC.Effective.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec83087_3808_1_26 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec83087_3808_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676510215881857130049127348))

@[reducible] noncomputable def ec83087_3808_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_52

@[reducible] noncomputable def ec83087_3808_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec83087_3808_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec83087_3808_1_59 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec83087_3808_1_45

@[reducible] noncomputable def ec83087_3808_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_56

@[reducible] noncomputable def ec83087_3808_1_64 :
    OAI.NumberTheory.ABC.Effective.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_60 (OAI.NumberTheory.ABC.Effective.Params.X p)

@[reducible] noncomputable def ec83087_3808_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_63

@[reducible] noncomputable def ec83087_3808_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_65

@[reducible] noncomputable def ec83087_3808_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676510215881857130049127348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_1) :=
  fun (L : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676510215881857130049127348) ec83087_3808_1_1 (ec83087_3808_1_11 L) ec83087_3808_1_55

@[reducible] noncomputable def ec83087_3808_1_70 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_64 p ec83087_3808_1_21

@[reducible] noncomputable def ec83087_3808_1_72 :
    Nat :=
  Nat.add ec83087_3808_1_46 ec83087_3808_1_51

@[reducible] noncomputable def ec83087_3808_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_66

@[reducible] noncomputable def ec83087_3808_1_75 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_64 p ec83087_3808_1_24

@[reducible] noncomputable def ec83087_3808_1_76 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_70 p)

@[reducible] noncomputable def ec83087_3808_1_77 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_75 p)

@[reducible] noncomputable def ec83087_3808_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_73

@[reducible] noncomputable def ec83087_3808_1_81 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_4 (ec83087_3808_1_70 p)

@[reducible] noncomputable def ec83087_3808_1_82 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_60 (ec83087_3808_1_26 p) ec83087_3808_1_27

@[reducible] noncomputable def ec83087_3808_1_84 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_60 (ec83087_3808_1_20 p) ec83087_3808_1_29

@[reducible] noncomputable def ec83087_3808_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_80

@[reducible] noncomputable def ec83087_3808_1_87 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3808_1_84 p)

@[reducible] noncomputable def ec83087_3808_1_88 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ Real.exp (ec83087_3808_1_82 p)

@[reducible] noncomputable def ec83087_3808_1_91 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_81 p)

@[reducible] noncomputable def ec83087_3808_1_92 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_84 p)

@[reducible] noncomputable def ec83087_3808_1_93 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_82 p)

@[reducible] noncomputable def ec83087_3808_1_94 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_87 p)

@[reducible] noncomputable def ec83087_3808_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_86

@[reducible] noncomputable def ec83087_3808_1_96 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_88 p)

@[reducible] noncomputable def ec83087_3808_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_95

@[reducible] noncomputable def ec83087_3808_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_97

@[reducible] noncomputable def ec83087_3808_1_101 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_39 ec83087_3808_1_71 (ec83087_3808_1_26 p)

@[reducible] noncomputable def ec83087_3808_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_98

@[reducible] noncomputable def ec83087_3808_1_103 :
    Nat :=
  Nat.add ec83087_3808_1_59 ec83087_3808_1_72

@[reducible] noncomputable def ec83087_3808_1_104 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_101 p)

@[reducible] noncomputable def ec83087_3808_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_102

@[reducible] noncomputable def ec83087_3808_1_108 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_4 (ec83087_3808_1_101 p)

@[reducible] noncomputable def ec83087_3808_1_109 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_50 ec83087_3808_1_35 (ec83087_3808_1_70 p)

@[reducible] noncomputable def ec83087_3808_1_110 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3808_1_39 ec83087_3808_1_35 (ec83087_3808_1_81 p)

@[reducible] noncomputable def ec83087_3808_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_105

@[reducible] noncomputable def ec83087_3808_1_113 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_108 p)

@[reducible] noncomputable def ec83087_3808_1_114 :
    OAI.NumberTheory.ABC.Effective.Params → Real :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3808_1_110 p)

@[reducible] noncomputable def ec83087_3808_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676510215881857130049127348) ec83087_3808_1_111

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

namespace LogValuation

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

/-! ## Basic rules -/

/-! ## Group-valued interface -/

/-! ## Scalar field, functoriality, and order -/

instance instFaithfulMap [v.Faithful] (f : Γ →+o Δ) : (v.map f).Faithful where
  eq_bot_iff' := WithBot.map_eq_bot_iff.trans v.eq_bot_iff

end LogValuation

end

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Extension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending valuations

* `exists_subring_with_center` supplies a valuation with a specified center.
* `ofSubring` represents a valuation ring as a log valuation
  surjecting onto its additive value group (with bottom element).
* `LogValuation.exists_extension` extends a log valuation, with divisible group,
  to an algebraic extension of fields (keeping the same target).
-/

section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open _root_.ValuationSubring

open IsLocalRing

/-- Log valuation associated to a valuation ring, surjecting onto the
value group (with bottom). -/
noncomputable def ofSubring (S : ValuationSubring K) :
    LogValuation K (Additive S.ValueGroupˣ) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  LogValuation.ofValuation (S.valuation.map e.toMonoidWithZeroHom (OrderHomClass.monotone e))

end

open Polynomial

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Gauss
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted Gauss valuations

For a log valuation `v`, `v.gauss g` is its Gauss extension to polynomials,
assigning weight `g` to the variable. `v.mvGauss g` does the same for
multivariate polynomials. More generally, `v.monoidGauss w` concerns an additive
monoid algebra (with `UniqueSums`) with weights given by an additive map.
Weights are group-valued; the coefficient-ring valuation need not be faithful.

For the univariate and multivariate versions we express the universal property:
this is the **greatest** valuation bounded by `v` on coefficients and by
the given weights on variables (`le_gauss_iff`, `le_mvGauss_iff`).

The `UniqueSums` strategy is analogous to Mathlib's
`Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

instance instFaithfulAddMonoidAlgebraMonoidGauss [v.Faithful] : (v.monoidGauss w).Faithful where
  eq_bot_iff' {p} := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    by_contra hp
    obtain ⟨i, hi, he⟩ := v.exists_mem_eq_monoidGauss w hp
    exact WithBot.add_ne_bot.mpr ⟨v.ne_bot (Finsupp.mem_support_iff.mp hi),
      WithBot.coe_ne_bot⟩ (he.trans h)

end Monoid

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

instance instFaithfulMvPolynomialMvGauss [v.Faithful] : (v.mvGauss g).Faithful :=
  inferInstanceAs (v.monoidGauss (M := σ →₀ ℕ) (Finsupp.weight g)).Faithful

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.LogValuation_Trivial
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.RingTheory.LogValuation.instFaithfulAddMonoidAlgebraMonoidGauss _root_.OAI.RingTheory.LogValuation.instFaithfulMvPolynomialMvGauss
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trivial valuation

`LogValuation.trivialValuation A Γ` for a domain `A`, and criterion for a valuation on
a field to be trivial.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in
/-- The trivial valuation; zero on nonzero elements. -/
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

instance instFaithfulTrivialValuation : (trivialValuation A Γ).Faithful where
  eq_bot_iff' := by
    classical
    exact Valuation.one_apply_eq_zero_iff (Γ₀ := Γᵐ⁰)

end Trivial

end

end OAI.RingTheory.LogValuation
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}

variable [DecidableEq I] [Fintype V]

variable {G : Map V} {n p : V → I}

theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => ite_eq_right (not_exists.mp hn d)
  omega

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi

theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y

    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp

theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [ite_eq_left ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [ite_eq_right ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]

  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, add_zero]
    split <;> omega

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [ite_eq_right hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega

/-! ## Iterating -/

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)

  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

/-! ## Names by intervals -/

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]

theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left]; rfl
  · exact fun _ _ e => by rw [ite_eq_right]; exact e

theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [ite_eq_right]; exact fun e => hj e.1

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate -/

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Price_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

end Wires

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Flat_Profile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs.
-/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/-- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/-- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

attribute [instance] Amplifier.finU Amplifier.finH Amplifier.nonemptyH

/-- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/-- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

attribute [instance] Label.fin Label.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

attribute [instance] Book.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

open Filter

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Robust_Final
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

variable (o : Plane)

/-! ## Pricing the protocol -/

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

variable (f : Side → Plane)

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

/-! ## The wire length estimate -/

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

/-- Object (tensor up to layout isomorphism). -/
def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance instOneObj : One (Obj S) := ⟨(Raw.one S).obj⟩

instance instMulObj : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

/-! ### Bounds -/

@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)

lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)

lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩

structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖

variable {k l : ℕ}

namespace Raw

lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx

lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩

lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x

@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl

lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl

lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

/-! ### Allowed objects -/

variable {m : Mode}

namespace Obj

def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x

lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]

lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl

lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

/-! ### Wires -/

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

/-- Star of wires sharing one endpoint. -/
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

/-! ### One bounded restriction -/

/-- `Realizes r L k T`: `T` in layout `L` is realized from `r` by local restriction
with all kernel entries bounded in norm by `2^k`. Cf. `Layout.Res`. -/
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

/-- Compose another pure kernel, paying for its size and the intermediate dimension. -/
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Multiplexing using wires. For each label i, push r forward by an i-dependent
local map and multiply by a scalar. Add these using one restriction, consuming only
one r (and a star of label wires). -/
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  -- Center reads first endpoints; select only constant labels and apply the scalar.
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  -- Each site reads its label at second endpoint and applies the local function.
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-- Approximate agreement in the given mode and precision. -/
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * gi a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close
variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

/-! ### Rounding pure tensors -/

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := gi a / 2 ^ p
  have e : 2 ^ p * w = gi a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - gi a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

/-! ### Simulations -/

/-- One piece is available from a supply. -/
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

/-- Simulate `T` from resources `A`, in mode `m` at precision `p`, with entropy budget `h`
and kernel bound parameter `k`. -/
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

/-- A site mapping chosen independently on each supplying object. -/
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

/-- At one length (precision, entropy and kernel-bound bits are parameters). -/
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

end Play

open Filter

/-- An asymptotic comparison at precision rate p (bits per length)
and entropy budget 1/d (we will quantify over positive d). -/
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

/-- Exponential bound. -/
def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))

lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)

lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

@[ext]
structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN

variable {S S' S'' : Type} {m : Mode}

namespace Traj

@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩

lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)

instance instPartialOrder : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)

instance instSemilatticeSup : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)

def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _

instance instOne : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩

instance instMul : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }

instance instCommMonoid : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)

instance instSupDistrib : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

/-- Change mode of trajectory from modular to strict (more objects allowed). -/
def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

/-- Transaction (simulation) preorder: arbitrarily high precision rate
and low entropy rate. -/
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

/-! ### Individual objects and units -/

open Classical in
/-- Powers trajectory. Defaults to one for disallowed objects. -/
def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dite_eq_left ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite
variable [Fintype S] [Nonempty S]

/-! ### Root-stable comparison -/

/-- The two directions of stability under sampling at n/k and taking kth power.
We need one direction for each side of the desired comparison. -/
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

/-! ### Price extensions -/

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

/-- Relocate sites; choice of where they go can depend on the object in the menu. -/
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

/-! ### Baskets -/

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

/-- One kind of letter. -/
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

/-- Each multiplicity is linear in the budget. -/
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

/-! #### Stability -/

variable [Fintype S] [Nonempty S]

/-! #### Basket prices -/

variable {v : Traj S m → ℝ}

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in
/-- Basket price is at most a nonnegative bound on the price-to-weight ratio of
each letter.

We compare basket powers with a *finite* join of rays: at length n we round up to
multiplicities that are multiples of n; with k copies of the basket to start with,
the relative cost overhead can be made arbitrarily small. -/
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, if_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply ite_eq_right
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dite_eq_left h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

end Strict

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))

abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3

lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)

def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos

abbrev boundary (u v) := (horiz u).prod (vert v)

/-! ### Real tables from a complex dyadic contraction -/

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))

def amount (t : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)

end Square

open WireGeometry Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Tensor_WireGeometry_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ
abbrev wl {S : Type} := @Layout.wire S

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type}

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end


