-- Prove2me | solution 1 for MIPStarRE.LDT.MakingMeasurementsProjective.projectiveNonMeasurement_of_sourceAlmostProjective_zero
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T04:34:37.156128+00:00
-- url     : https://prove2.me/submissions/2b2ab2af-6129-42ef-a0c0-916bec1fae32

/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/MakingMeasurementsProjective/SpectralTruncation/ProjectiveNonMeasurement.lean
-/
/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/MakingMeasurementsProjective/QXPLayer/Core.lean
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/LIDT/MIPStarRE/LDT/MakingMeasurementsProjective/SpectralTruncation/ProjectiveNonMeasurement.lean (solution of MIPStarRE.LDT.MakingMeasurementsProjective.projectiveNonMeasurement_of_sourceAlmostProjective_zero);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Nonneg.Basic
import Mathlib.Algebra.Order.Nonneg.Module
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nonempty
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real
import Definitions.hex_db.hex_56.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_61.hex_cb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_5c.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_98.hex_93.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_a4.hex_ae.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_43.hex_65.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_b9.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_6d.hex_44.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_eb.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_89.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_f1.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_6a.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_9e.hex_70.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_6b.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_53.hex_87.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_8c.hex_40.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_d5.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_ed.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_5a.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_62.hex_98.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_b0.hex_cd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_67.hex_d5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_43.hex_75.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_29.hex_1b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_8a.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_34.hex_ab.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ConsistencyBridges
import Definitions.hex_2f.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_68.hex_4c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_56.hex_23.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_5f.hex_5a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_73.hex_17.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_2f.hex_ca.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_Core
import Definitions.hex_df.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_26.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_ProjectiveNonMeasurement
import Theorems.hex_3d.hex_7d.Thm_MIPStarRE_LDT_Measurement_outcome_hermitian
import Theorems.hex_59.hex_80.Thm_MIPStarRE_LDT_ev_mono
import Theorems.hex_5e.hex_15.Thm_MIPStarRE_LDT_ev_real_smul

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPStarRE.LDT.MakingMeasurementsProjective
noncomputable section
open scoped BigOperators MatrixOrder Matrix ComplexOrder
open MIPStarRE.LDT
set_option backward.isDefEq.respectTransparency false
universe uOutcome uι
/-- The truncation error is `√ζ`. -/
lemma spectralTruncationError_eq_sqrt (ζ : Error) :
    spectralTruncationError ζ = Real.sqrt ζ := by
  simp [spectralTruncationError, Real.sqrt_eq_rpow]
end
end MIPStarRE.LDT.MakingMeasurementsProjective

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPStarRE.LDT.MakingMeasurementsProjective
open scoped BigOperators MatrixOrder Matrix ComplexOrder
open MIPStarRE.LDT
set_option backward.isDefEq.respectTransparency false
universe uOutcome uι
theorem _root_.solution
    {Outcome : Type uOutcome} [Fintype Outcome]
    {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (ψ : QuantumState ι) (A : Measurement Outcome ι)
    (hsource : ∑ a, ev ψ (A.outcome a - A.outcome a * A.outcome a) ≤ 0) :
    projectiveNonMeasurement ψ A 0 := by
  classical
  refine ⟨roundedProjectorFamily A 0, ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro a
    exact roundedProjectorFamily_projective A 0 a
  · constructor
    have hq :
        qSDDOp ψ (A.toSubMeas : OpFamily Outcome ι) (roundedProjectorFamily A 0) ≤ 0 := by
      have hzero_terms := sourceAlmostProjective_eq_zero_per_outcome ψ A hsource
      unfold qSDDOp qSDDCore
      have hterm_le :
          ∀ a : Outcome,
            ev ψ (((A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)ᴴ) *
              (A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)) ≤ 0 := by
        intro a
        have hherm : (A.outcome a).IsHermitian := A.outcome_hermitian a
        let defect : Error → Error := fun x => x - x ^ (2 : Nat)
        let gap : Error → Error := fun x => (x - truncationCutoff 0 x) ^ (2 : Nat)
        let ratio : ι → Error := fun i =>
          if hfi : hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat) = 0 then 0
          else (hherm.eigenvalues i - truncationCutoff 0 (hherm.eigenvalues i)) ^ (2 : Nat) /
            (hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat))
        let K : Error := ∑ i : ι, ratio i
        have hratio_nonneg : ∀ i : ι, 0 ≤ ratio i := by
          intro i
          dsimp [ratio]
          by_cases hfi : hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat) = 0
          · simpa only [hfi, if_pos] using (show (0 : Error) ≤ 0 by positivity)
          · have hx0 : 0 ≤ hherm.eigenvalues i :=
              outcome_spectrum_nonneg A a (hherm.eigenvalues i)
                (hherm.eigenvalues_mem_spectrum_real i)
            have hx1 : hherm.eigenvalues i ≤ 1 :=
              outcome_spectrum_le_one A a (hherm.eigenvalues i)
                (hherm.eigenvalues_mem_spectrum_real i)
            have hdef_nonneg : 0 ≤ defect (hherm.eigenvalues i) := by
              dsimp [defect]
              nlinarith [hx0, hx1]
            have hgap_nonneg :
                0 ≤
                  (hherm.eigenvalues i - truncationCutoff 0 (hherm.eigenvalues i)) ^
                    (2 : Nat) := by
              exact sq_nonneg _
            simpa [hfi, defect] using div_nonneg hgap_nonneg hdef_nonneg
        have hgap_le :
            ∀ x ∈ spectrum ℝ (A.outcome a), gap x ≤ K * defect x := by
          intro x hx
          rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
          rcases hx with ⟨i, rfl⟩
          have hx0 : 0 ≤ hherm.eigenvalues i :=
            outcome_spectrum_nonneg A a (hherm.eigenvalues i)
              (hherm.eigenvalues_mem_spectrum_real i)
          have hx1 : hherm.eigenvalues i ≤ 1 :=
            outcome_spectrum_le_one A a (hherm.eigenvalues i)
              (hherm.eigenvalues_mem_spectrum_real i)
          have hratio_le : ratio i ≤ K := by
            dsimp [K]
            simpa using
              Finset.single_le_sum (fun j _ => hratio_nonneg j)
                (by simp : i ∈ Finset.univ)
          dsimp [ratio, defect, gap]
          by_cases hfi : hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat) = 0
          · have hmul : hherm.eigenvalues i * (1 - hherm.eigenvalues i) = 0 := by
              nlinarith [hfi]
            rcases mul_eq_zero.mp hmul with hzero | hone
            · have : hherm.eigenvalues i = 0 := hzero
              norm_num [truncationCutoff, this]
            · have : hherm.eigenvalues i = 1 := by linarith
              norm_num [truncationCutoff, this]
          · have hdef_nonneg : 0 ≤ hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat) := by
              nlinarith [hx0, hx1]
            have hratio_eq :
                (hherm.eigenvalues i - truncationCutoff 0 (hherm.eigenvalues i)) ^ (2 : Nat) =
                  ratio i * (hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat)) := by
              have hdef_ne : hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat) ≠ 0 := by
                simpa using hfi
              dsimp [ratio]
              rw [if_neg hfi]
              exact (div_mul_cancel₀ _ hdef_ne).symm
            calc
              (hherm.eigenvalues i - truncationCutoff 0 (hherm.eigenvalues i)) ^ (2 : Nat)
                = ratio i * (hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat)) := hratio_eq
              _ ≤ K * (hherm.eigenvalues i - hherm.eigenvalues i ^ (2 : Nat)) := by
                    gcongr
        have hmono :
            cfc gap (A.outcome a) ≤ cfc (fun x : Error => K * defect x) (A.outcome a) := by
          apply cfc_mono (R := ℝ) (a := A.outcome a)
            (hf := continuousOn_outcome_spectrum A a gap)
            (hg := continuousOn_outcome_spectrum A a (fun x : Error => K * defect x))
          exact hgap_le
        have hsa : IsSelfAdjoint (A.outcome a) := hherm.isSelfAdjoint
        have hleft :
            cfc gap (A.outcome a) =
              (A.outcome a - (roundedProjectorFamily A 0).outcome a) *
                (A.outcome a - (roundedProjectorFamily A 0).outcome a) := by
          have hid : cfc (R := ℝ) (id : Error → Error) (A.outcome a) = A.outcome a := by
            change cfc (fun x : Error => x) (A.outcome a) = A.outcome a
            exact cfc_id' ℝ (A.outcome a) (ha := hsa)
          have hsub :
              cfc (fun x : Error => x - truncationCutoff 0 x) (A.outcome a) =
                A.outcome a - cfc (truncationCutoff 0) (A.outcome a) := by
            calc
              cfc (fun x : Error => x - truncationCutoff 0 x) (A.outcome a)
                = cfc (R := ℝ) (id : Error → Error) (A.outcome a) -
                    cfc (truncationCutoff 0) (A.outcome a) := by
                    simpa using
                      (cfc_sub (R := ℝ) (f := id) (g := truncationCutoff 0) (a := A.outcome a)
                        (hf := continuousOn_outcome_spectrum A a id)
                        (hg := continuousOn_outcome_spectrum A a (truncationCutoff 0)))
              _ = A.outcome a - cfc (truncationCutoff 0) (A.outcome a) := by
                    rw [hid]
          calc
            cfc gap (A.outcome a)
              = cfc (fun x : Error => x - truncationCutoff 0 x) (A.outcome a) ^ 2 := by
                  exact cfc_pow (R := ℝ)
                    (fun x : Error => x - truncationCutoff 0 x) 2 (A.outcome a)
                    (hf := continuousOn_outcome_spectrum A a
                      (fun x : Error => x - truncationCutoff 0 x))
                    (ha := hsa)
            _ = (A.outcome a - cfc (truncationCutoff 0) (A.outcome a)) ^ 2 := by rw [hsub]
            _ = (A.outcome a - (roundedProjectorFamily A 0).outcome a) *
                  (A.outcome a - (roundedProjectorFamily A 0).outcome a) := by
                  simp [roundedProjectorFamily, pow_two]
        have hright :
            cfc (fun x : Error => K * defect x) (A.outcome a) =
              (K : Error) • (A.outcome a - A.outcome a * A.outcome a) := by
          have hid : cfc (R := ℝ) (id : Error → Error) (A.outcome a) = A.outcome a := by
            change cfc (fun x : Error => x) (A.outcome a) = A.outcome a
            exact cfc_id' ℝ (A.outcome a) (ha := hsa)
          have hsub :
              cfc defect (A.outcome a) = A.outcome a - A.outcome a * A.outcome a := by
            calc
              cfc defect (A.outcome a)
                = cfc (R := ℝ) (id : Error → Error) (A.outcome a) -
                    cfc (fun x : Error => x ^ (2 : Nat)) (A.outcome a) := by
                    simpa using
                      (cfc_sub (R := ℝ) (f := id)
                        (g := fun x : Error => x ^ (2 : Nat)) (a := A.outcome a)
                        (hf := continuousOn_outcome_spectrum A a id)
                        (hg := continuousOn_outcome_spectrum A a (fun x : Error => x ^ (2 : Nat))))
              _ = A.outcome a - cfc (fun x : Error => x ^ (2 : Nat)) (A.outcome a) := by
                    rw [hid]
              _ = A.outcome a - A.outcome a * A.outcome a := by
                    rw [cfc_pow_id (R := ℝ) (A.outcome a) 2 (ha := hsa)]
                    simp [pow_two]
          calc
            cfc (fun x : Error => K * defect x) (A.outcome a)
              = (K : Error) • cfc defect (A.outcome a) := by
                  exact cfc_const_mul (R := ℝ) K defect (A.outcome a)
                    (hf := continuousOn_outcome_spectrum A a defect)
            _ = (K : Error) • (A.outcome a - A.outcome a * A.outcome a) := by rw [hsub]
        have hdiff_herm :
            (A.outcome a - (roundedProjectorFamily A 0).outcome a).IsHermitian := by
          exact (show (A.outcome a).IsHermitian from A.outcome_hermitian a).sub
            (roundedProjectorFamily_projective A 0 a).isSelfAdjoint.isHermitian
        have hmain :
            (A.outcome a - (roundedProjectorFamily A 0).outcome a) *
                (A.outcome a - (roundedProjectorFamily A 0).outcome a) ≤
              (K : Error) • (A.outcome a - A.outcome a * A.outcome a) := by
          rw [← hleft, ← hright]
          exact hmono
        calc
          ev ψ (((A.outcome a - (roundedProjectorFamily A 0).outcome a)ᴴ) *
              (A.outcome a - (roundedProjectorFamily A 0).outcome a))
            = ev ψ ((A.outcome a - (roundedProjectorFamily A 0).outcome a) *
                (A.outcome a - (roundedProjectorFamily A 0).outcome a)) := by
                simp [hdiff_herm.eq]
          _ ≤ ev ψ ((K : Error) • (A.outcome a - A.outcome a * A.outcome a)) :=
              ev_mono ψ _ _ hmain
          _ = K * ev ψ (A.outcome a - A.outcome a * A.outcome a) := by
              simpa using ev_real_smul ψ K (A.outcome a - A.outcome a * A.outcome a)
          _ = 0 := by rw [hzero_terms a, mul_zero]
      have hsum_le :
          ∑ a : Outcome,
              ev ψ (((A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)ᴴ) *
                (A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)) ≤
            ∑ a : Outcome, 0 := by
        refine Finset.sum_le_sum ?_
        intro a _
        exact hterm_le a
      have hsum_zero :
          ∑ a : Outcome,
              ev ψ (((A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)ᴴ) *
                (A.toSubMeas.outcome a - (roundedProjectorFamily A 0).outcome a)) ≤ 0 := by
        simpa using hsum_le
      exact hsum_zero
    simpa [sddErrorOp, avgOver, uniformDistribution, constOpFamily,
      spectralTruncationError_eq_sqrt, Real.sqrt_zero] using hq
  · have htotal :
        (roundedProjectorFamily A 0).total ≤ (1 : MIPStarRE.Quantum.Op ι) :=
      roundedProjectorFamily_total_le_one_zero A
    simpa [spectralTruncationError_eq_sqrt, Real.sqrt_zero, roundedProjectorFamily] using htotal
end MIPStarRE.LDT.MakingMeasurementsProjective
