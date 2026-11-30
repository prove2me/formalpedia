-- Prove2me | Definitions.hex_02.hex_49.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonProjective
-- name    : MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonProjective
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T03:04:57.260486+00:00
-- url     : https://prove2.me/theorems/024980df-6734-4ab1-9033-eb5d9cbb930b
-- title:
--   Definitions of ComparisonProjective: Preliminary comparison theorems: projective converse Projective-case converse of `prop:simeq-to-approx`
-- statement:
--   The definitions of the module `MIPRE.Background.LIDT.MIPStarRE.LDT.Preliminaries.ComparisonProjective` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Preliminary comparison theorems: projective converse. Projective-case converse of `prop:simeq-to-approx`. This lemma lives in a sibling module to `ComparisonCore` because its proof uses `projSubMeas_diagMass_eq_mass`, which is introduced in `SwitchSandwichPrep.Core`, downstream of `ComparisonCore`. The imports above are chosen to make the direct dependencies explicit rather than relying on transitive re-exports through `SwitchSandwichPrep.Core`: `ComparisonCore` is the sibling comparison module, `ConsistencyBridges` supplies the `BipartiteSDDRel`/`ConsRel` bridging machinery, and…
--
--   The module is vendored read-only, with the authors' permission, from [LionSR/MIPStarRE](https://github.com/LionSR/MIPStarRE) (Sirui Lu and the MIPStarRE contributors, Apache 2.0; commit and upstream path in the file header) by `scripts/vendor-lidt.py`.
--
--   **Embedded lemmas** (1): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `two_questionConsistency_eq_questionSDD_of_projective_heterogeneous`.
--
--   The bundle holds no definition of its own: it carries the lemmas listed above, which later bundles and proofs import.
--
--   **Formalization Note** The bundle is the module `MIPRE.Background.LIDT.MIPStarRE.LDT.Preliminaries.ComparisonProjective` (`MIPRE/Background/LIDT/MIPStarRE/LDT/Preliminaries/ComparisonProjective.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 24 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/LIDT/MIPStarRE/LDT/Preliminaries/ComparisonProjective.lean

/-
Copyright (c) 2026 Sirui Lu and the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, with the
authors' permission. Vendored from https://github.com/LionSR/MIPStarRE
(commit 507e8122, 2026-08-25) by scripts/vendor-lidt.py; do not edit by hand.
Upstream path: MIPStarRE/LDT/Preliminaries/ComparisonProjective.lean
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/LIDT/MIPStarRE/LDT/Preliminaries/ComparisonProjective.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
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
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Finite.Defs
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
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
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
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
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
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Hausdorff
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
import Definitions.hex_43.hex_75.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_29.hex_1b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_8a.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_34.hex_ab.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ConsistencyBridges
import Theorems.hex_19.hex_d9.Thm_MIPStarRE_LDT_Preliminaries_projSubMeas_diagMass_eq_mass
import Theorems.hex_bb.hex_eb.Thm_MIPStarRE_LDT_ProjSubMeas_outcome_hermitian
import Theorems.hex_32.hex_e8.Thm_MIPStarRE_LDT_ev_mul_comm_of_psd
import Theorems.hex_ea.hex_d1.Thm_MIPStarRE_LDT_ev_sub
import Theorems.hex_6b.hex_52.Thm_MIPStarRE_LDT_leftTensor_mul_leftTensor
import Theorems.hex_b3.hex_95.Thm_MIPStarRE_LDT_leftTensor_one
import Theorems.hex_96.hex_92.Thm_MIPStarRE_LDT_qSDD_nonneg
import Theorems.hex_5d.hex_11.Thm_MIPStarRE_LDT_rightTensor_mul_rightTensor
import Theorems.hex_5d.hex_45.Thm_MIPStarRE_LDT_rightTensor_one

set_option backward.isDefEq.respectTransparency false

/-!
# Preliminary comparison theorems: projective converse

Projective-case converse of `prop:simeq-to-approx`. This lemma lives in a
sibling module to `ComparisonCore` because its proof uses
`projSubMeas_diagMass_eq_mass`, which is introduced in
`SwitchSandwichPrep.Core`, downstream of `ComparisonCore`.

The imports above are chosen to make the direct dependencies explicit rather
than relying on transitive re-exports through `SwitchSandwichPrep.Core`:
`ComparisonCore` is the sibling comparison module, `ConsistencyBridges`
supplies the `BipartiteSDDRel`/`ConsRel` bridging machinery, and
`SwitchSandwichPrep.Core` provides `projSubMeas_diagMass_eq_mass`.
-/

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.LDT.Preliminaries

open MIPStarRE.LDT

-- The heterogeneous proof expands the projective identity on the tensor-product
-- space; the final algebra is the same as the same-space theorem above, but the
-- generated matrix expressions are larger.
lemma two_questionConsistency_eq_questionSDD_of_projective_heterogeneous
    {Outcome : Type*} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype Outcome]
    (ψ : QuantumState (ιA × ιB)) (A : ProjMeas Outcome ιA) (B : ProjMeas Outcome ιB) :
    2 * qConsDefect ψ
        (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
        (rightPlacedSubMeas (ιA := ιA) B.toSubMeas) =
      qSDD ψ
        (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
        (rightPlacedSubMeas (ιA := ιA) B.toSubMeas) := by
  let ALeft : ProjSubMeas Outcome (ιA × ιB) :=
    { toSubMeas := leftPlacedSubMeas (ιB := ιB) A.toSubMeas
      proj := fun a => by simp [leftPlacedSubMeas, leftTensor_mul_leftTensor, A.proj a] }
  let BRight : ProjSubMeas Outcome (ιA × ιB) :=
    { toSubMeas := rightPlacedSubMeas (ιA := ιA) B.toSubMeas
      proj := fun a => by simp [rightPlacedSubMeas, rightTensor_mul_rightTensor, B.proj a] }
  let totalMass : Error := ev ψ (1 : MIPStarRE.Quantum.Op (ιA × ιB))
  let overlap : Error :=
    ∑ a : Outcome, ev ψ (ALeft.outcome a * BRight.outcome a)
  have hdiagA :
      ∑ a : Outcome, ev ψ (ALeft.outcome a * ALeft.outcome a) = totalMass := by
    calc
      ∑ a : Outcome, ev ψ (ALeft.outcome a * ALeft.outcome a)
        = ev ψ ALeft.total := projSubMeas_diagMass_eq_mass ψ ALeft
      _ = ev ψ (leftTensor (ι₂ := ιB) A.total) := by rfl
      _ = ev ψ (leftTensor (ι₂ := ιB) (1 : MIPStarRE.Quantum.Op ιA)) := by
            rw [A.total_eq_one]
      _ = totalMass := by
            rw [leftTensor_one (ι₁ := ιA) (ι₂ := ιB)]
  have hdiagB :
      ∑ a : Outcome, ev ψ (BRight.outcome a * BRight.outcome a) = totalMass := by
    calc
      ∑ a : Outcome, ev ψ (BRight.outcome a * BRight.outcome a)
        = ev ψ BRight.total := projSubMeas_diagMass_eq_mass ψ BRight
      _ = ev ψ (rightTensor (ι₁ := ιA) B.total) := by rfl
      _ = ev ψ (rightTensor (ι₁ := ιA) (1 : MIPStarRE.Quantum.Op ιB)) := by
            rw [B.total_eq_one]
      _ = totalMass := by
            rw [rightTensor_one (ι₁ := ιA) (ι₂ := ιB)]
  have h_expand :
      ∀ a : Outcome,
        ev ψ (((ALeft.outcome a - BRight.outcome a)ᴴ) *
              (ALeft.outcome a - BRight.outcome a)) =
          ev ψ (ALeft.outcome a * ALeft.outcome a) +
            ev ψ (BRight.outcome a * BRight.outcome a) -
            2 * ev ψ (ALeft.outcome a * BRight.outcome a) := by
    intro a
    have hcomm :
        ev ψ (BRight.outcome a * ALeft.outcome a) =
          ev ψ (ALeft.outcome a * BRight.outcome a) :=
      ev_mul_comm_of_psd ψ _ _ (BRight.outcome_pos a) (ALeft.outcome_pos a)
    calc
      ev ψ (((ALeft.outcome a - BRight.outcome a)ᴴ) *
            (ALeft.outcome a - BRight.outcome a))
        = ev ψ ((ALeft.outcome a * ALeft.outcome a - ALeft.outcome a * BRight.outcome a) -
            (BRight.outcome a * ALeft.outcome a - BRight.outcome a * BRight.outcome a)) := by
              congr 1
              simp [sub_mul, mul_sub, ProjSubMeas.outcome_hermitian]
              abel
      _ = ev ψ (ALeft.outcome a * ALeft.outcome a) -
            ev ψ (ALeft.outcome a * BRight.outcome a) -
            (ev ψ (BRight.outcome a * ALeft.outcome a) -
              ev ψ (BRight.outcome a * BRight.outcome a)) := by
              rw [ev_sub, ev_sub, ev_sub]
      _ = ev ψ (ALeft.outcome a * ALeft.outcome a) +
            ev ψ (BRight.outcome a * BRight.outcome a) -
            2 * ev ψ (ALeft.outcome a * BRight.outcome a) := by
              rw [hcomm]
              ring
  have hqSDD :
      qSDD ψ
          (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
          (rightPlacedSubMeas (ιA := ιA) B.toSubMeas) =
        2 * (totalMass - overlap) := by
    unfold qSDD qSDDCore overlap
    calc
      ∑ a : Outcome,
          ev ψ
            ((((leftPlacedSubMeas (ιB := ιB) A.toSubMeas).outcome a -
                (rightPlacedSubMeas (ιA := ιA) B.toSubMeas).outcome a)ᴴ) *
              ((leftPlacedSubMeas (ιB := ιB) A.toSubMeas).outcome a -
                (rightPlacedSubMeas (ιA := ιA) B.toSubMeas).outcome a))
        = ∑ a : Outcome,
            (ev ψ (ALeft.outcome a * ALeft.outcome a) +
              ev ψ (BRight.outcome a * BRight.outcome a) -
              2 * ev ψ (ALeft.outcome a * BRight.outcome a)) := by
              refine Finset.sum_congr rfl ?_
              intro a _
              simpa [ALeft, BRight] using h_expand a
      _ = (∑ a : Outcome, ev ψ (ALeft.outcome a * ALeft.outcome a)) +
            (∑ a : Outcome, ev ψ (BRight.outcome a * BRight.outcome a)) -
            2 * ∑ a : Outcome, ev ψ (ALeft.outcome a * BRight.outcome a) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (totalMass - overlap) := by
              rw [hdiagA, hdiagB]
              simp [overlap]
              ring
  have hgap_nonneg : 0 ≤ totalMass - overlap := by
    have hnonneg :=
      qSDD_nonneg ψ
        (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
        (rightPlacedSubMeas (ιA := ιA) B.toSubMeas)
    rw [hqSDD] at hnonneg
    linarith
  have hqCons :
      qConsDefect ψ
          (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
          (rightPlacedSubMeas (ιA := ιA) B.toSubMeas) =
        totalMass - overlap := by
    unfold qConsDefect qMatchMass
    have htotal :
        ev ψ
            ((leftPlacedSubMeas (ιB := ιB) A.toSubMeas).total *
              (rightPlacedSubMeas (ιA := ιA) B.toSubMeas).total)
          = totalMass := by
      calc
        ev ψ
            ((leftPlacedSubMeas (ιB := ιB) A.toSubMeas).total *
              (rightPlacedSubMeas (ιA := ιA) B.toSubMeas).total)
          = ev ψ (leftTensor (ι₂ := ιB) A.total * rightTensor (ι₁ := ιA) B.total) := by
              try rfl -- vendoring compile fix (Lean v4.33): the previous step may close the goal
        _ = ev ψ
              (leftTensor (ι₂ := ιB) (1 : MIPStarRE.Quantum.Op ιA) *
                rightTensor (ι₁ := ιA) (1 : MIPStarRE.Quantum.Op ιB)) := by
              rw [A.total_eq_one, B.total_eq_one]
        _ = ev ψ (1 : MIPStarRE.Quantum.Op (ιA × ιB)) := by
              rw [leftTensor_one (ι₁ := ιA) (ι₂ := ιB),
                rightTensor_one (ι₁ := ιA) (ι₂ := ιB)]
              simp
        _ = totalMass := rfl
    rw [htotal, max_eq_right hgap_nonneg]
  calc
    2 * qConsDefect ψ
        (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
        (rightPlacedSubMeas (ιA := ιA) B.toSubMeas)
      = 2 * (totalMass - overlap) := by rw [hqCons]
    _ = qSDD ψ
        (leftPlacedSubMeas (ιB := ιB) A.toSubMeas)
        (rightPlacedSubMeas (ιA := ιA) B.toSubMeas) := by rw [hqSDD]

end MIPStarRE.LDT.Preliminaries


