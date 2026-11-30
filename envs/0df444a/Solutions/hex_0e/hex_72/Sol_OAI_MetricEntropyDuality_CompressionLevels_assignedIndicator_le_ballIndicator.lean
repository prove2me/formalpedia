-- Prove2me | solution 1 for OAI.MetricEntropyDuality.CompressionLevels.assignedIndicator_le_ballIndicator
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T22:53:30.707913+00:00
-- url     : https://prove2.me/submissions/79658b3c-e51b-4f18-b357-4cf00fa37a1c

import Mathlib
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Definitions.hex_bf.hex_6a.Def_MetricEntropyDuality
import Definitions.hex_c5.hex_81.Def_OAI_Analysis_MetricEntropy_FormDimension
import Definitions.hex_bc.hex_37.Def_OAI_Analysis_MetricEntropy_Parameters
import Definitions.hex_33.hex_1d.Def_OAI_Analysis_MetricEntropy_SymmetricIndex
import Definitions.hex_94.hex_40.Def_OAI_Analysis_MetricEntropy_SymmetricForms
import Definitions.hex_1f.hex_c1.Def_OAI_Analysis_MetricEntropy_Basic
import Definitions.hex_61.hex_8f.Def_OAI_Analysis_MetricEntropy_EntropyPair
import Definitions.hex_21.hex_c2.Def_OAI_Analysis_MetricEntropy_SupportPolar
import Definitions.hex_3f.hex_48.Def_OAI_Analysis_MetricEntropy_PolarCover
import Definitions.hex_49.hex_1b.Def_OAI_Analysis_MetricEntropy_CoordinateTransport
import Definitions.hex_ee.hex_ec.Def_OAI_Analysis_MetricEntropy_DirectionTuples
import Definitions.hex_7d.hex_88.Def_OAI_Analysis_MetricEntropy_FiniteProductCounting
import Definitions.hex_7b.hex_85.Def_OAI_Analysis_MetricEntropy_DirectionSampling
import Definitions.hex_ae.hex_65.Def_OAI_Analysis_MetricEntropy_SymmetricMultiplicity
import Definitions.hex_ed.hex_fb.Def_OAI_Analysis_MetricEntropy_FormPolynomials
import Definitions.hex_70.hex_0e.Def_OAI_Analysis_MetricEntropy_PolynomialZeroBound
import Definitions.hex_8a.hex_aa.Def_OAI_Analysis_MetricEntropy_FormContraction
import Definitions.hex_17.hex_9a.Def_OAI_Analysis_MetricEntropy_PartitionGraph
import Definitions.hex_a9.hex_bf.Def_OAI_Analysis_MetricEntropy_FieldGraphSeparation
import Definitions.hex_ba.hex_fa.Def_OAI_Analysis_MetricEntropy_LogProfile
import Definitions.hex_87.hex_01.Def_OAI_Analysis_MetricEntropy_GraphProfile
import Definitions.hex_e7.hex_9e.Def_OAI_Analysis_MetricEntropy_FiniteFieldRows
import Definitions.hex_69.hex_13.Def_OAI_Analysis_MetricEntropy_GreedyPivots
import Definitions.hex_5e.hex_83.Def_OAI_Analysis_MetricEntropy_CompressionLevels

open OAI OAI.MetricEntropyDuality OAI.MetricEntropyDuality.CompressionLevels
universe uX uY uK uι uLabel
open scoped BigOperators Classical
variable {X : Type uX} {Y : Type uY} {K : Type uK} {ι : Type uι} {Label : ι → Type uLabel}


theorem solution
    (L : (i : ι) → X → Label i) (v : Y → X) (T : Y → Finset ι)
    (i : ι) (j : ℕ) (centers rep : K → X) (assignment : Y → Option K)
    (hassign : ∀ y k, assignment y = some k →
      i ∈ T y ∧ PartitionGraph.near L (T y) j (centers k) (v y))
    (hrep : ∀ k, L i (rep k) = L i (centers k)) (x : X) (y : Y) :
    assignedIndicator L T rep assignment j x y ≤
      ballIndicator L (T y) (3 * j + 2) x (v y) := by
  unfold assignedIndicator
  cases ha : assignment y with
  | none =>
    simp only
    unfold ballIndicator; split_ifs <;> norm_num
  | some k =>
    simp only
    obtain ⟨hi, hnear⟩ := hassign y k ha
    unfold ballIndicator
    by_cases hx : PartitionGraph.near L (T y) (2 * j + 1) x (rep k)
    · rw [if_pos hx, if_pos]
      unfold PartitionGraph.near PartitionGraph.distance at hx hnear ⊢
      have h1 : (PartitionGraph.graph L (T y)).edist (rep k) (centers k) ≤ 1 := by
        by_cases he : rep k = centers k
        · rw [he, SimpleGraph.edist_self]; exact zero_le_one
        · have hadj : (PartitionGraph.graph L (T y)).Adj (rep k) (centers k) :=
            (PartitionGraph.adj_iff L (T y)).mpr ⟨he, i, hi, hrep k⟩
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      calc (PartitionGraph.graph L (T y)).edist x (v y)
          ≤ (PartitionGraph.graph L (T y)).edist x (rep k) +
            (PartitionGraph.graph L (T y)).edist (rep k) (v y) := SimpleGraph.edist_triangle
        _ ≤ (PartitionGraph.graph L (T y)).edist x (rep k) +
            ((PartitionGraph.graph L (T y)).edist (rep k) (centers k) +
              (PartitionGraph.graph L (T y)).edist (centers k) (v y)) :=
            add_le_add_right SimpleGraph.edist_triangle _
        _ ≤ ((2 * j + 1 : ℕ) : ℕ∞) + (1 + (j : ℕ∞)) := add_le_add hx (add_le_add h1 hnear)
        _ = ((3 * j + 2 : ℕ) : ℕ∞) := by push_cast; ring
    · rw [if_neg hx]; split_ifs <;> norm_num

