-- Prove2me | Definitions.hex_95.hex_7c.Def_ECQit01
-- name    : ECQit01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:13.122722+00:00
-- url     : https://prove2.me/theorems/957c75ea-d673-54bb-ab87-f25fc59f5df9
-- title:
--   Finite quantum states, maps and purifications
-- statement:
--   A state is a positive semidefinite complex matrix of trace one. Partial traces give the marginal states. A finite ensemble $(p_x,\rho_x)$ determines the average $\sum_x p_x\rho_x$ and the state $\sum_x p_x |x\rangle\langle x|\otimes\rho_x$ with an orthogonal classical register. The supporting matrix lemmas describe Kraus maps, isometries and purifications.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/ReferenceUnitary.lean

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Util.Matrix -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

/-- Complex square matrices over a finite system label type. -/
abbrev CMatrix (a : Type u) :=
  Matrix a a Complex

variable {a : Type u} {b : Type v}

/-- `Tr_A`: trace out the first system of a bipartite matrix. -/
def partialTraceA [Fintype a] (X : CMatrix (Prod a b)) : CMatrix b :=
  fun j j' => Finset.univ.sum fun i : a => X (i, j) (i, j')

/-- `Tr_B`: trace out the second system of a bipartite matrix. -/
def partialTraceB [Fintype b] (X : CMatrix (Prod a b)) : CMatrix a :=
  fun i i' => Finset.univ.sum fun j : b => X (i, j) (i', j)

/-- Taking `Tr_A` preserves the full matrix trace. -/
theorem partialTraceA_trace [Fintype a] [Fintype b] (X : CMatrix (Prod a b)) :
    (partialTraceA (a := a) (b := b) X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp [partialTraceA, Matrix.diag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Taking `Tr_B` preserves the full matrix trace. -/
theorem partialTraceB_trace [Fintype a] [Fintype b] (X : CMatrix (Prod a b)) :
    (partialTraceB (a := a) (b := b) X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp [partialTraceB, Matrix.diag]
  rw [Fintype.sum_prod_type]

/-- Partial trace on the first subsystem preserves positive semidefiniteness. -/
theorem partialTraceA_posSemidef [Fintype a] [Fintype b]
    {M : CMatrix (Prod a b)} (hM : M.PosSemidef) :
    (partialTraceA M).PosSemidef := by
  let block : a → CMatrix b := fun i => M.submatrix (fun j : b => (i, j)) (fun j : b => (i, j))
  have hsum : (∑ i : a, block i).PosSemidef := by
    classical
    refine Finset.induction_on (s := Finset.univ) ?_ ?_
    · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix b).PosSemidef)
    · intro i s his hs
      simpa [Finset.sum_insert his, block] using
        (hM.submatrix (fun j : b => (i, j))).add hs
  convert hsum using 1
  ext j j'
  simp [partialTraceA, block, Matrix.sum_apply]

/-- Partial trace on the second subsystem preserves positive semidefiniteness. -/
theorem partialTraceB_posSemidef [Fintype a] [Fintype b]
    {M : CMatrix (Prod a b)} (hM : M.PosSemidef) :
    (partialTraceB M).PosSemidef := by
  let block : b → CMatrix a := fun j => M.submatrix (fun i : a => (i, j)) (fun i : a => (i, j))
  have hsum : (∑ j : b, block j).PosSemidef := by
    classical
    refine Finset.induction_on (s := Finset.univ) ?_ ?_
    · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix a).PosSemidef)
    · intro j s hjs hs
      simpa [Finset.sum_insert hjs, block] using
        (hM.submatrix (fun i : a => (i, j))).add hs
  convert hsum using 1
  ext i i'
  simp [partialTraceB, block, Matrix.sum_apply]

/-- The classical projector |x><x| = Matrix.single x x 1 is positive semidefinite. -/
theorem posSemidef_single [Fintype a] [DecidableEq a] (x : a) :
    Matrix.PosSemidef (Matrix.single x x (1 : ℂ)) := by
  rw [← Matrix.diagonal_single x (1 : ℂ)]
  exact Matrix.PosSemidef.diagonal fun y => by
    by_cases h : y = x <;> simp [h]

/-- A matrix unit on a product index is a Kronecker product of matrix units. -/
theorem single_prod_eq_kronecker_single [DecidableEq a] [DecidableEq b]
    (i i' : a) (j j' : b) :
    Matrix.single (i, j) (i', j') (1 : Complex) =
      Matrix.kronecker (Matrix.single i i' (1 : Complex))
        (Matrix.single j j' (1 : Complex)) := by
  ext x y
  cases x with
  | mk x1 x2 =>
    cases y with
    | mk y1 y2 =>
      by_cases hi : i = x1 <;> by_cases hj : j = x2 <;>
        by_cases hi' : i' = y1 <;> by_cases hj' : j' = y2 <;>
        simp [Matrix.single, Matrix.kronecker, Matrix.kroneckerMap_apply,
          Prod.ext_iff, hi, hj, hi', hj']

/-- Trace of a diagonal matrix unit. -/
theorem trace_single_one [Fintype a] [DecidableEq a] (i i' : a) :
    (Matrix.single i i' (1 : Complex)).trace = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h
    simp [Matrix.trace, Matrix.single]
  · have hzero : forall x : a, Matrix.single i i' (1 : Complex) x x = 0 := by
      intro x
      by_cases hx : i = x
      · subst hx
        have hne : i' ≠ i := by
          intro h'
          exact h h'.symm
        simp [Matrix.single, hne]
      · simp [Matrix.single, hx]
    rw [Matrix.trace]
    simp [h]

/-- Delta collapse for the trace of product-index matrix units. -/
theorem sum_delta_trace [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) :
    (∑ ab : Prod a b, ∑ ab' : Prod a b,
      X ab ab' * ((if ab.1 = ab'.1 then (1 : Complex) else 0) *
        (if ab.2 = ab'.2 then (1 : Complex) else 0))) = X.trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl ?_
  intro ab _
  calc
    (∑ ab' : Prod a b,
      X ab ab' * ((if ab.1 = ab'.1 then (1 : Complex) else 0) *
        (if ab.2 = ab'.2 then (1 : Complex) else 0))) =
        X ab ab * ((if ab.1 = ab.1 then (1 : Complex) else 0) *
          (if ab.2 = ab.2 then (1 : Complex) else 0)) := by
      refine Finset.sum_eq_single ab ?_ ?_
      · intro ab' _ hne
        by_cases h1 : ab.1 = ab'.1
        · by_cases h2 : ab.2 = ab'.2
          · exact False.elim (hne (Prod.ext h1.symm h2.symm))
          · simp [h1, h2]
        · simp [h1]
      · intro hnot
        simp at hnot
    _ = X ab ab := by
      simp

end

end QIT
end

/- QIT.Core.State -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

/-- A finite-dimensional density state. -/
structure State (a : Type u) [Fintype a] [DecidableEq a] where
  matrix : CMatrix a
  pos : matrix.PosSemidef
  trace_eq_one : matrix.trace = 1

namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Density states are equal when their matrices are equal. -/
@[ext]
theorem ext {rho sigma : State a} (h : rho.matrix = sigma.matrix) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl

/-- A normalized finite-dimensional state has a nonempty index type. -/
theorem nonempty (rho : State a) : Nonempty a := by
  classical
  by_contra h
  have : IsEmpty a := not_nonempty_iff.mp h
  have htrace := rho.trace_eq_one
  simp [Matrix.trace] at htrace

/-- Relabel a density state along a finite basis equivalence. -/
def reindex {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (rho : State α) (e : α ≃ β) : State β where
  matrix := rho.matrix.submatrix e.symm e.symm
  pos := rho.pos.submatrix e.symm
  trace_eq_one := by
    rw [← rho.trace_eq_one, Matrix.trace]
    apply Fintype.sum_equiv e.symm
    intro x
    rfl

@[simp]
theorem reindex_matrix {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (rho : State α) (e : α ≃ β) :
    (rho.reindex e).matrix = rho.matrix.submatrix e.symm e.symm := rfl

/-- Product state as a Kronecker product. -/
def prod (rho : State a) (sigma : State b) : State (Prod a b) where
  matrix := Matrix.kronecker rho.matrix sigma.matrix
  pos := rho.pos.kronecker sigma.pos
  trace_eq_one := by
    change (Matrix.kroneckerMap (fun x y => x * y) rho.matrix sigma.matrix).trace = 1
    rw [Matrix.trace_kronecker, rho.trace_eq_one, sigma.trace_eq_one]
    norm_num

/-- Marginal state on the first subsystem. -/
def marginalA (rho : State (Prod a b)) : State a where
  matrix := partialTraceB (a := a) (b := b) rho.matrix
  pos := partialTraceB_posSemidef rho.pos
  trace_eq_one := by
    rw [partialTraceB_trace, rho.trace_eq_one]

/-- Marginal state on the second subsystem. -/
def marginalB (rho : State (Prod a b)) : State b where
  matrix := partialTraceA (a := a) (b := b) rho.matrix
  pos := partialTraceA_posSemidef rho.pos
  trace_eq_one := by
    rw [partialTraceA_trace, rho.trace_eq_one]

@[simp]
theorem marginalA_matrix (rho : State (Prod a b)) :
    rho.marginalA.matrix = partialTraceB (a := a) (b := b) rho.matrix := rfl

@[simp]
theorem marginalB_matrix (rho : State (Prod a b)) :
    rho.marginalB.matrix = partialTraceA (a := a) (b := b) rho.matrix := rfl

variable [Fintype c] [DecidableEq c]

/-- Marginal state on `AB` from a left-associated tripartite state `ABC`. -/
def marginalAB (rho : State (Prod (Prod a b) c)) : State (Prod a b) :=
  marginalA rho

/-- Marginal state on `BC` from a left-associated tripartite state `ABC`. -/
def marginalBC (rho : State (Prod (Prod a b) c)) : State (Prod b c) where
  matrix := fun bc bc' =>
    Finset.univ.sum fun i : a => rho.matrix ((i, bc.1), bc.2) ((i, bc'.1), bc'.2)
  pos := by
    let block : a → CMatrix (Prod b c) := fun i =>
      rho.matrix.submatrix
        (fun bc : Prod b c => ((i, bc.1), bc.2))
        (fun bc : Prod b c => ((i, bc.1), bc.2))
    have hsum : (∑ i : a, block i).PosSemidef := by
      classical
      refine Finset.induction_on (s := Finset.univ) ?_ ?_
      · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix (Prod b c)).PosSemidef)
      · intro i s his hs
        simpa [Finset.sum_insert his, block] using
          (rho.pos.submatrix (fun bc : Prod b c => ((i, bc.1), bc.2))).add hs
    have hmatrix : (fun bc bc' =>
        ∑ i : a, rho.matrix ((i, bc.1), bc.2) ((i, bc'.1), bc'.2)) = ∑ i, block i := by
      ext bc bc'
      simp [block, Matrix.sum_apply]
    exact hmatrix.symm ▸ hsum

  trace_eq_one := by
    rw [← rho.trace_eq_one]
    rw [Matrix.trace]
    change
      (∑ bc : Prod b c, ∑ i : a,
        rho.matrix ((i, bc.1), bc.2) ((i, bc.1), bc.2)) =
      ∑ x : Prod (Prod a b) c, rho.matrix x x
    calc
      (∑ bc : Prod b c, ∑ i : a,
          rho.matrix ((i, bc.1), bc.2) ((i, bc.1), bc.2)) =
          ∑ i : a, ∑ bc : Prod b c,
            rho.matrix ((i, bc.1), bc.2) ((i, bc.1), bc.2) := by
        rw [Finset.sum_comm]
      _ = ∑ x : Prod (Prod a b) c, rho.matrix x x := by
        simp [Fintype.sum_prod_type]

/-- Marginal state on `AC` from a left-associated tripartite state `ABC`. -/
def marginalAC (rho : State (Prod (Prod a b) c)) : State (Prod a c) where
  matrix := fun ac ac' =>
    Finset.univ.sum fun j : b => rho.matrix ((ac.1, j), ac.2) ((ac'.1, j), ac'.2)
  pos := by
    let block : b → CMatrix (Prod a c) := fun j =>
      rho.matrix.submatrix
        (fun ac : Prod a c => ((ac.1, j), ac.2))
        (fun ac : Prod a c => ((ac.1, j), ac.2))
    have hsum : (∑ j : b, block j).PosSemidef := by
      classical
      refine Finset.induction_on (s := Finset.univ) ?_ ?_
      · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix (Prod a c)).PosSemidef)
      · intro j s hjs hs
        simpa [Finset.sum_insert hjs, block] using
          (rho.pos.submatrix (fun ac : Prod a c => ((ac.1, j), ac.2))).add hs
    have hmatrix : (fun ac ac' =>
        ∑ i : b, rho.matrix ((ac.1, i), ac.2) ((ac'.1, i), ac'.2)) = ∑ i, block i := by
      ext ac ac'
      simp [block, Matrix.sum_apply]
    exact hmatrix.symm ▸ hsum

  trace_eq_one := by
    rw [← rho.trace_eq_one]
    rw [Matrix.trace]
    change
      (∑ ac : Prod a c, ∑ j : b,
        rho.matrix ((ac.1, j), ac.2) ((ac.1, j), ac.2)) =
      ∑ x : Prod (Prod a b) c, rho.matrix x x
    calc
      (∑ ac : Prod a c, ∑ j : b,
          rho.matrix ((ac.1, j), ac.2) ((ac.1, j), ac.2)) =
          ∑ j : b, ∑ ac : Prod a c,
            rho.matrix ((ac.1, j), ac.2) ((ac.1, j), ac.2) := by
        rw [Finset.sum_comm]
      _ = ∑ x : Prod (Prod a b) c, rho.matrix x x := by
        simp [Fintype.sum_prod_type]
        rw [Finset.sum_comm]

/-- Marginal state on `B` from a left-associated tripartite state `ABC`. -/
def marginalBOfABC (rho : State (Prod (Prod a b) c)) : State b :=
  rho.marginalAB.marginalB

@[simp]
theorem marginalAB_eq_marginalA (rho : State (Prod (Prod a b) c)) :
    rho.marginalAB = rho.marginalA := rfl

@[simp]
theorem marginalBOfABC_eq (rho : State (Prod (Prod a b) c)) :
    rho.marginalBOfABC = rho.marginalAB.marginalB := rfl

end State

end

end QIT
end

/- QIT.Core.Map -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A complex-linear map between finite matrix spaces. -/
abbrev MatrixMap (a : Type u) (b : Type v) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :=
  CMatrix a →ₗ[Complex] CMatrix b

namespace MatrixMap

/-- Choi matrix of a finite-dimensional matrix map. -/
def choi (Phi : MatrixMap a b) : CMatrix (Prod a b) :=
  fun ij kl => Phi (Matrix.single ij.1 kl.1 (1 : Complex)) ij.2 kl.2

/-- Choi-positive formulation of complete positivity. -/
def IsCompletelyPositive (Phi : MatrixMap a b) : Prop :=
  (choi Phi).PosSemidef

/-- Trace-preserving condition. -/
def IsTracePreserving (Phi : MatrixMap a b) : Prop :=
  forall X : CMatrix a, (Phi X).trace = X.trace

/-- Expand a matrix map over matrix units. -/
theorem map_eq_sum_single (Phi : MatrixMap a b) (X : CMatrix a) :
    Phi X = ∑ i : a, ∑ i' : a,
      X i i' • Phi (Matrix.single i i' (1 : Complex)) := by
  calc
    Phi X = Phi (∑ i : a, ∑ i' : a, Matrix.single i i' (X i i')) := by
      congr
      exact Matrix.matrix_eq_sum_single X
    _ = ∑ i : a, ∑ i' : a,
        X i i' • Phi (Matrix.single i i' (1 : Complex)) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro i' _
      have hsingle :
          Matrix.single i i' (X i i') =
            X i i' • Matrix.single i i' (1 : Complex) := by
        ext r s
        simp [Matrix.single]
      rw [hsingle, map_smul]

/-- Trace expansion of a matrix map over matrix units. -/
theorem trace_map_eq_sum_single (Phi : MatrixMap a b) (X : CMatrix a) :
    (Phi X).trace = ∑ i : a, ∑ i' : a,
      X i i' * (Phi (Matrix.single i i' (1 : Complex))).trace := by
  rw [map_eq_sum_single Phi X]
  simp [Matrix.trace_sum, Matrix.trace_smul]

/-- Kraus-form matrix map `X ↦ ∑ k, K k * X * (K k)ᴴ`. -/
def ofKraus {κ : Type w} [Fintype κ] (K : κ -> Matrix b a Complex) : MatrixMap a b where
  toFun X := ∑ k : κ, K k * X * (K k).conjTranspose
  map_add' X Y := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]

/-- Kraus-form maps preserve positive semidefinite matrices. -/
theorem ofKraus_mapsPositive {κ : Type w} [Fintype κ] (K : κ -> Matrix b a Complex) :
    forall X : CMatrix a, X.PosSemidef -> (ofKraus K X).PosSemidef := by
  intro X hX
  rw [ofKraus]
  exact Matrix.posSemidef_sum Finset.univ
    (fun k _ => hX.mul_mul_conjTranspose_same (K k))

/-- Heisenberg adjoint of a Kraus-form map. -/
def krausAdjoint {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (E : CMatrix b) : CMatrix a :=
  ∑ k : κ, Matrix.conjTranspose (K k) * E * K k

omit [DecidableEq a] [DecidableEq b] in
/-- Kraus Heisenberg adjoints preserve positive semidefinite effects. -/
theorem krausAdjoint_mapsPositive {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) :
    ∀ E : CMatrix b, E.PosSemidef → (krausAdjoint K E).PosSemidef := by
  intro E hE
  rw [krausAdjoint]
  exact Matrix.posSemidef_sum Finset.univ fun k _ =>
    Matrix.PosSemidef.conjTranspose_mul_mul_same hE (K k)

/-- Trace duality between a Kraus map and its Heisenberg adjoint. -/
theorem ofKraus_trace_duality {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (X : CMatrix a) (E : CMatrix b) :
    (((ofKraus K) X) * E).trace = (X * krausAdjoint K E).trace := by
  simp [ofKraus, krausAdjoint, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let Kk : Matrix b a ℂ := K k
  let KkH : Matrix a b ℂ := Matrix.conjTranspose Kk
  calc
    ((K k * X * Matrix.conjTranspose (K k)) * E).trace =
        ((Kk * X * KkH) * E).trace := by rfl
    _ = (E * (Kk * X * KkH)).trace := by rw [Matrix.trace_mul_comm]
    _ = ((E * Kk) * (X * KkH)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((X * KkH) * (E * Kk)).trace := by rw [Matrix.trace_mul_comm]
    _ = (X * (KkH * E * Kk)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (X * (Matrix.conjTranspose (K k) * E * K k)).trace := by rfl

/-- Conjugating each Kraus operator on the output/input sides conjugates the
corresponding Kraus map around the original map. -/
theorem ofKraus_conjugated_apply {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (T : CMatrix b) (S X : CMatrix a) :
    ofKraus (fun k => T * K k * S) X =
      T * ofKraus K (S * X * star S) * star T := by
  change (∑ k, (T * K k * S) * X * Matrix.conjTranspose (T * K k * S)) =
    T * (∑ k, K k * (S * X * star S) * Matrix.conjTranspose (K k)) * star T
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hTct : Matrix.conjTranspose T = star T := by
    rw [← Matrix.star_eq_conjTranspose]
  have hSct : Matrix.conjTranspose S = star S := by
    rw [← Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSct, hTct]
  simp [Matrix.mul_assoc]

/-- A trace-preserving Kraus map has unital Heisenberg adjoint. -/
theorem krausAdjoint_one_of_tracePreserving {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (hTP : IsTracePreserving (ofKraus K)) :
    krausAdjoint K (1 : CMatrix b) = 1 := by
  apply Matrix.ext
  intro i j
  let X : CMatrix a := Matrix.single j i (1 : ℂ)
  have htrace := hTP X
  have hdual :
      (((ofKraus K) X) * (1 : CMatrix b)).trace =
        (X * krausAdjoint K (1 : CMatrix b)).trace :=
    ofKraus_trace_duality K X (1 : CMatrix b)
  rw [Matrix.mul_one] at hdual
  rw [hdual] at htrace
  have hsingle_trace :
      (X * krausAdjoint K (1 : CMatrix b)).trace =
        (krausAdjoint K (1 : CMatrix b)) i j := by
    simp [X, Matrix.trace_single_mul]
  have hXtrace : X.trace = if j = i then (1 : ℂ) else 0 := by
    by_cases hji : j = i
    · subst hji
      simp [X, Matrix.trace, Matrix.single]
    · have hij : i ≠ j := by
        intro hij
        exact hji hij.symm
      simp [X, Matrix.trace, Matrix.single, hji, hij]
  have hOne : (1 : CMatrix a) i j = if j = i then (1 : ℂ) else 0 := by
    by_cases hji : j = i
    · subst hji
      simp
    · have hij : i ≠ j := by
        intro hij
        exact hji hij.symm
      simp [hji, hij]
  calc
    krausAdjoint K (1 : CMatrix b) i j =
        (X * krausAdjoint K (1 : CMatrix b)).trace := hsingle_trace.symm
    _ = X.trace := htrace
    _ = (1 : CMatrix a) i j := by rw [hXtrace, hOne]

section KrausKadison

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- A PSD idempotent has PSD complement. -/
theorem posSemidef_one_sub_of_posSemidef_idempotent
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : CMatrix ι)
    (hPpos : P.PosSemidef) (hPid : P * P = P) :
    (1 - P).PosSemidef := by
  let Q : CMatrix ι := 1 - P
  have hPherm : P.IsHermitian := hPpos.isHermitian
  have hQherm : Q.IsHermitian := by
    dsimp [Q]
    exact Matrix.IsHermitian.sub (by simp [Matrix.IsHermitian]) hPherm
  have hQid : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - P) * (1 - P) = (1 - P) * 1 - (1 - P) * P := by
        rw [Matrix.mul_sub]
      _ = (1 - P) - (1 * P - P * P) := by
        rw [Matrix.mul_one, Matrix.sub_mul]
      _ = 1 - P := by
        rw [Matrix.one_mul, hPid]
        abel
  have hPSD : (Matrix.conjTranspose Q * Q).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self Q
  convert hPSD using 1
  rw [hQherm.eq, hQid]

/-- Stinespring stack matrix associated to a Kraus family. -/
def krausStinespringMatrix (K : κ → Matrix b a ℂ) : Matrix (b × κ) a ℂ :=
  fun yk x => K yk.2 yk.1 x

omit [Fintype a] [DecidableEq κ] in
/-- The Stinespring stack is an isometry exactly when the Kraus adjoint is
unital. -/
theorem krausStinespringMatrix_isometry_of_krausAdjoint_one
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    Matrix.conjTranspose (krausStinespringMatrix K) *
        krausStinespringMatrix K = (1 : CMatrix a) := by
  ext i j
  have hentry := congrFun (congrFun hK i) j
  simp only [krausAdjoint, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
  simp only [krausStinespringMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simpa [mul_comm] using hentry

/-- The Stinespring projection associated to a unital Kraus adjoint has a PSD
orthogonal complement. This is the projection-positivity core behind the
Kadison/variance step in the sandwiched Renyi variational route. -/
theorem krausStinespringMatrix_projection_complement_posSemidef
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    (1 - krausStinespringMatrix K * Matrix.conjTranspose (krausStinespringMatrix K)
      ).PosSemidef := by
  let S : Matrix (b × κ) a ℂ := krausStinespringMatrix K
  have hS : Matrix.conjTranspose S * S = (1 : CMatrix a) := by
    simpa [S] using krausStinespringMatrix_isometry_of_krausAdjoint_one K hK
  have hPpos : (S * Matrix.conjTranspose S).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (Matrix.conjTranspose S)
  have hPid : (S * Matrix.conjTranspose S) * (S * Matrix.conjTranspose S) =
      S * Matrix.conjTranspose S := by
    calc
      (S * Matrix.conjTranspose S) * (S * Matrix.conjTranspose S) =
          S * (Matrix.conjTranspose S * (S * Matrix.conjTranspose S)) := by
            exact Matrix.mul_assoc S (Matrix.conjTranspose S) (S * Matrix.conjTranspose S)
      _ = S * ((Matrix.conjTranspose S * S) * Matrix.conjTranspose S) := by
            exact congrArg (fun M => S * M)
              (Matrix.mul_assoc (Matrix.conjTranspose S) S (Matrix.conjTranspose S)).symm
      _ = S * ((1 : CMatrix a) * Matrix.conjTranspose S) := by
            exact congrArg (fun M : CMatrix a => S * (M * Matrix.conjTranspose S)) hS
      _ = S * Matrix.conjTranspose S := by
            exact congrArg (fun M => S * M)
              (Matrix.one_mul (Matrix.conjTranspose S))
  simpa [S] using
    posSemidef_one_sub_of_posSemidef_idempotent
      (S * Matrix.conjTranspose S) hPpos hPid

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- Kraus Heisenberg adjoints are Stinespring compressions. -/
theorem krausAdjoint_eq_stinespring
    (K : κ → Matrix b a ℂ) (E : CMatrix b) :
    krausAdjoint K E =
      Matrix.conjTranspose (krausStinespringMatrix K) *
        Matrix.kronecker E (1 : CMatrix κ) *
          krausStinespringMatrix K := by
  ext i j
  simp [krausAdjoint, krausStinespringMatrix, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_comm]
  rw [Finset.sum_comm]

/-- Positivity of the Stinespring variance term
`(T S)ᴴ (I - S Sᴴ) (T S)`.

Together with the Stinespring compression identity, this is the positive part of
Kadison's inequality for unital Kraus adjoints. -/
theorem krausStinespring_varianceTerm_posSemidef
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1)
    (T : CMatrix (b × κ)) :
    (Matrix.conjTranspose (T * krausStinespringMatrix K) *
        (1 - krausStinespringMatrix K * Matrix.conjTranspose (krausStinespringMatrix K)) *
          (T * krausStinespringMatrix K)).PosSemidef := by
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same
    (krausStinespringMatrix_projection_complement_posSemidef K hK)
    (T * krausStinespringMatrix K)

omit [DecidableEq b] in
/-- Multiplying a Stinespring block observable by its adjoint multiplies the
observed operators in the same order. -/
theorem krausStinespring_observable_conjTranspose_mul
    (E : CMatrix b) :
    Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) *
        Matrix.kronecker E (1 : CMatrix κ) =
      Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
  have hct :
      Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) =
        Matrix.kronecker (Matrix.conjTranspose E) (Matrix.conjTranspose (1 : CMatrix κ)) := by
    simpa [Matrix.kronecker] using Matrix.conjTranspose_kronecker E (1 : CMatrix κ)
  calc
    Matrix.conjTranspose (Matrix.kronecker E (1 : CMatrix κ)) *
        Matrix.kronecker E (1 : CMatrix κ) =
        Matrix.kronecker (Matrix.conjTranspose E) (Matrix.conjTranspose (1 : CMatrix κ)) *
          Matrix.kronecker E (1 : CMatrix κ) := by
            rw [hct]
    _ = Matrix.kronecker (Matrix.conjTranspose E * E)
        (Matrix.conjTranspose (1 : CMatrix κ) * (1 : CMatrix κ)) := by
            exact (Matrix.mul_kronecker_mul (Matrix.conjTranspose E) E
              (Matrix.conjTranspose (1 : CMatrix κ)) (1 : CMatrix κ)).symm
    _ = Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
            simp

/-- Kadison-Schwarz inequality for a unital Kraus Heisenberg adjoint:
`Φ†(E)ᴴ Φ†(E) ≤ Φ†(EᴴE)` for arbitrary `E`. -/
theorem krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1)
    (E : CMatrix b) :
    Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E ≤
      krausAdjoint K (Matrix.conjTranspose E * E) := by
  let S : Matrix (b × κ) a ℂ := krausStinespringMatrix K
  let T : CMatrix (b × κ) := Matrix.kronecker E (1 : CMatrix κ)
  have hTstarT :
      Matrix.conjTranspose T * T =
        Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) := by
    simpa [T] using krausStinespring_observable_conjTranspose_mul (κ := κ) E
  have hmain :
      (Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) * (T * S)
        ).PosSemidef := by
    simpa [S] using krausStinespring_varianceTerm_posSemidef K hK T
  have hdiff :
      krausAdjoint K (Matrix.conjTranspose E * E) -
          Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E =
        Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) * (T * S) := by
    calc
      krausAdjoint K (Matrix.conjTranspose E * E) -
          Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E =
          (Matrix.conjTranspose S * (Matrix.conjTranspose T * T) * S) -
            Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
              (Matrix.conjTranspose S * T * S) := by
            rw [krausAdjoint_eq_stinespring K (Matrix.conjTranspose E * E),
              krausAdjoint_eq_stinespring K E]
            change Matrix.conjTranspose S *
                Matrix.kronecker (Matrix.conjTranspose E * E) (1 : CMatrix κ) * S -
                Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
                  (Matrix.conjTranspose S * T * S) =
                Matrix.conjTranspose S * (Matrix.conjTranspose T * T) * S -
                Matrix.conjTranspose (Matrix.conjTranspose S * T * S) *
                  (Matrix.conjTranspose S * T * S)
            rw [← hTstarT]
      _ = Matrix.conjTranspose S * Matrix.conjTranspose T *
            (1 - S * Matrix.conjTranspose S) * T * S := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.conjTranspose (T * S) * (1 - S * Matrix.conjTranspose S) *
            (T * S) := by
            rw [Matrix.conjTranspose_mul]
            simp [Matrix.mul_assoc]
  rw [Matrix.le_iff, hdiff]
  exact hmain

/-- Kadison-Schwarz inequality for trace-preserving Kraus maps, stated from
the Schrödinger-picture trace-preservation hypothesis. -/
theorem krausAdjoint_conjTranspose_mul_self_le_of_tracePreserving
    (K : κ → Matrix b a ℂ) (hTP : IsTracePreserving (ofKraus K))
    (E : CMatrix b) :
    Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E ≤
      krausAdjoint K (Matrix.conjTranspose E * E) :=
  krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one K
    (krausAdjoint_one_of_tracePreserving K hTP) E

end KrausKadison

/-- Choi matrix of a Kraus-form matrix map, as a sum of rank-one projectors. -/
theorem choi_ofKraus {κ : Type w} [Fintype κ] (K : κ -> Matrix b a Complex) :
    choi (ofKraus K) =
      ∑ k : κ, Matrix.vecMulVec
        (fun x : a × b => K k x.2 x.1)
        (fun x : a × b => star (K k x.2 x.1)) := by
  ext x y
  simp only [choi, ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.single,
    Matrix.vecMulVec]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine (Finset.sum_eq_single y.1 ?_ ?_).trans ?_
  · intro y' _ hy'
    simp [hy', eq_comm]
  · intro hnot
    simp at hnot
  · have hsum :
        (∑ x' : a, K k x.2 x' *
          (if x.1 = x' ∧ y.1 = y.1 then (1 : Complex) else 0)) =
          K k x.2 x.1 := by
      calc
        (∑ x' : a, K k x.2 x' *
          (if x.1 = x' ∧ y.1 = y.1 then (1 : Complex) else 0)) =
            K k x.2 x.1 *
              (if x.1 = x.1 ∧ y.1 = y.1 then (1 : Complex) else 0) := by
          refine Finset.sum_eq_single x.1 ?_ ?_
          · intro x' _ hx'
            have hxne : x.1 ≠ x' := by
              intro h
              exact hx' h.symm
            simp [hxne]
          · intro hnot
            simp at hnot
        _ = K k x.2 x.1 := by
          simp
    rw [hsum]

/-- Kraus-form maps are completely positive in the Choi-positive formulation. -/
theorem ofKraus_completelyPositive {κ : Type w} [Fintype κ]
    (K : κ -> Matrix b a Complex) :
    IsCompletelyPositive (ofKraus K) := by
  rw [IsCompletelyPositive, choi_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ (fun _ _ =>
    Matrix.posSemidef_vecMulVec_self_star _)

/-- Choi matrices determine finite-dimensional matrix maps. -/
theorem choi_inj {Phi Psi : MatrixMap a b} (h : choi Phi = choi Psi) :
    Phi = Psi := by
  apply LinearMap.ext
  intro X
  rw [map_eq_sum_single Phi X, map_eq_sum_single Psi X]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro i' _
  have hbasis :
      Phi (Matrix.single i i' (1 : Complex)) =
        Psi (Matrix.single i i' (1 : Complex)) := by
    ext p q
    have hij := congrFun (congrFun h (i, p)) (i', q)
    simpa [choi] using hij
  rw [hbasis]

/-- Choi-positive maps have a finite Kraus representation
[Wilde2011Qst, qit-notes.tex:8242-8262]. -/
theorem exists_kraus_of_choi_psd (Phi : MatrixMap a b)
    (hPhi : IsCompletelyPositive Phi) :
    ∃ K : (a × b) -> Matrix b a Complex, Phi = ofKraus K := by
  let K : (a × b) -> Matrix b a Complex := fun k y x =>
    (hPhi.1.eigenvectorUnitary.val : Matrix (a × b) (a × b) Complex) (x, y) k *
      (Real.sqrt (hPhi.1.eigenvalues k) : Complex)
  use K
  apply choi_inj
  rw [choi_ofKraus]
  convert Matrix.IsHermitian.spectral_theorem hPhi.1 using 1
  ext x y
  simp [K, Matrix.mul_apply, Matrix.vecMulVec]
  ring_nf
  simp [Matrix.sum_apply, Matrix.diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsqrt :
      ((Real.sqrt (hPhi.1.eigenvalues k) : Complex) ^ 2) =
        (hPhi.1.eigenvalues k : Complex) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hPhi.eigenvalues_nonneg k)]
  rw [hsqrt]

/-- Choi-positive complete positivity maps positive semidefinite inputs to
positive semidefinite outputs via the finite Kraus representation. -/
theorem isCompletelyPositive_mapsPositive (Phi : MatrixMap a b)
    (hPhi : IsCompletelyPositive Phi) :
    forall X : CMatrix a, X.PosSemidef -> (Phi X).PosSemidef := by
  obtain ⟨K, hK⟩ := exists_kraus_of_choi_psd Phi hPhi
  intro X hX
  rw [hK]
  exact ofKraus_mapsPositive K X hX

variable {c : Type w}
variable [Fintype c] [DecidableEq c]

/-- Composition of Kraus-form maps is again a Kraus-form map, with pairwise
products of Kraus operators. -/
theorem ofKraus_comp_ofKraus {κ : Type x} {ι : Type y} [Fintype κ] [Fintype ι]
    (L : ι -> Matrix c b Complex) (K : κ -> Matrix b a Complex) :
    (ofKraus L).comp (ofKraus K) =
      ofKraus (fun kl : κ × ι => L kl.2 * K kl.1) := by
  ext X i j
  simp [ofKraus, LinearMap.comp_apply, Matrix.sum_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- Complete positivity is stable under composition of finite matrix maps. -/
theorem isCompletelyPositive_comp (Psi : MatrixMap b c) (Phi : MatrixMap a b)
    (hPsi : IsCompletelyPositive Psi) (hPhi : IsCompletelyPositive Phi) :
    IsCompletelyPositive (Psi.comp Phi) := by
  obtain ⟨K, hK⟩ := exists_kraus_of_choi_psd Phi hPhi
  obtain ⟨L, hL⟩ := exists_kraus_of_choi_psd Psi hPsi
  rw [hL, hK, ofKraus_comp_ofKraus]
  exact ofKraus_completelyPositive _

variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Matrix-map Kronecker product. This is the linear-map layer for
tensor-product channels [HolevoGiovannetti2012QuantumChannels,
arxive.tex:965-974]. -/
def kron (Phi : MatrixMap a b) (Psi : MatrixMap c d) : MatrixMap (Prod a c) (Prod b d) where
  toFun X := fun bd bd' =>
    Finset.univ.sum fun j : c =>
    Finset.univ.sum fun j' : c =>
    Finset.univ.sum fun i : a =>
    Finset.univ.sum fun i' : a =>
      X (i, j) (i', j') * Phi (Matrix.single i i' (1 : Complex)) bd.1 bd'.1 *
        Psi (Matrix.single j j' (1 : Complex)) bd.2 bd'.2
  map_add' X Y := by
    ext bd bd'
    simp [add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' r X := by
    ext bd bd'
    change (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      (r * X (i, j) (i', j')) * Phi (Matrix.single i i' 1) bd.1 bd'.1 *
        Psi (Matrix.single j j' 1) bd.2 bd'.2) =
      r * (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
        X (i, j) (i', j') * Phi (Matrix.single i i' 1) bd.1 bd'.1 *
          Psi (Matrix.single j j' 1) bd.2 bd'.2)
    simp [mul_assoc, Finset.mul_sum]

/-- The Kronecker product of matrix maps acts componentwise on Kronecker
products of matrices. -/
theorem kron_apply_kronecker (Phi : MatrixMap a b) (Psi : MatrixMap c d)
    (X : CMatrix a) (Y : CMatrix c) :
    kron Phi Psi (Matrix.kronecker X Y) =
      Matrix.kronecker (Phi X) (Psi Y) := by
  ext bd bd'
  have hPhi := congrFun (congrFun (map_eq_sum_single Phi X) bd.1) bd'.1
  have hPsi := congrFun (congrFun (map_eq_sum_single Psi Y) bd.2) bd'.2
  simp only [Matrix.sum_apply] at hPhi hPsi
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hPhi, hPsi]
  change (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
    (X i i' * Y j j') * Phi (Matrix.single i i' 1) bd.1 bd'.1 *
      Psi (Matrix.single j j' 1) bd.2 bd'.2) = _
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Trace of the product map on a product matrix unit. -/
theorem trace_kron_single (Phi : MatrixMap a b) (Psi : MatrixMap c d)
    (i i' : a) (j j' : c) :
    (kron Phi Psi (Matrix.single (i, j) (i', j') (1 : Complex))).trace =
      (Phi (Matrix.single i i' (1 : Complex))).trace *
        (Psi (Matrix.single j j' (1 : Complex))).trace := by
  rw [single_prod_eq_kronecker_single, kron_apply_kronecker]
  exact Matrix.trace_kronecker _ _

/-- Trace preservation is stable under the Kronecker product of matrix maps. -/
theorem isTracePreserving_kron (Phi : MatrixMap a b) (Psi : MatrixMap c d)
    (hPhi : IsTracePreserving Phi) (hPsi : IsTracePreserving Psi) :
    IsTracePreserving (kron Phi Psi) := by
  intro X
  rw [trace_map_eq_sum_single (kron Phi Psi) X]
  calc
    (∑ ac : Prod a c, ∑ ac' : Prod a c,
        X ac ac' * (kron Phi Psi
          (Matrix.single ac ac' (1 : Complex))).trace) =
        ∑ ac : Prod a c, ∑ ac' : Prod a c,
          X ac ac' * ((if ac.1 = ac'.1 then (1 : Complex) else 0) *
            (if ac.2 = ac'.2 then (1 : Complex) else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro ac _
      refine Finset.sum_congr rfl ?_
      intro ac' _
      cases ac with
      | mk i j =>
        cases ac' with
        | mk i' j' =>
          rw [trace_kron_single, hPhi, hPsi, trace_single_one, trace_single_one]
    _ = X.trace := sum_delta_trace X

/-- Choi matrix of a Kronecker product of matrix maps, up to the product-index
reordering between `((a × c) × (b × d))` and `((a × b) × (c × d))`. -/
theorem choi_kron (Phi : MatrixMap a b) (Psi : MatrixMap c d) :
    choi (kron Phi Psi) =
      (Matrix.kronecker (choi Phi) (choi Psi)).submatrix
        (fun x : (a × c) × (b × d) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
        (fun x : (a × c) × (b × d) => ((x.1.1, x.2.1), (x.1.2, x.2.2))) := by
  ext acbd acbd'
  simp only [choi, Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [single_prod_eq_kronecker_single acbd.1.1 acbd'.1.1 acbd.1.2 acbd'.1.2,
    kron_apply_kronecker]
  rfl

/-- Complete positivity is stable under the Kronecker product of matrix maps
in the Choi-positive formulation. -/
theorem isCompletelyPositive_kron (Phi : MatrixMap a b) (Psi : MatrixMap c d)
    (hPhi : IsCompletelyPositive Phi) (hPsi : IsCompletelyPositive Psi) :
    IsCompletelyPositive (kron Phi Psi) := by
  rw [IsCompletelyPositive, choi_kron]
  exact (hPhi.kronecker hPsi).submatrix _

end MatrixMap

end

end QIT
end

/- QIT.Core.Channel -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A finite-dimensional CPTP channel. -/
structure Channel (a : Type u) (b : Type v) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] where
  map : MatrixMap a b
  completelyPositive : MatrixMap.IsCompletelyPositive map
  tracePreserving : MatrixMap.IsTracePreserving map
  mapsPositive : forall X : CMatrix a, X.PosSemidef -> (map X).PosSemidef

namespace Channel

def applyState (Phi : Channel a b) (rho : State a) : State b where
  matrix := Phi.map rho.matrix
  pos := Phi.mapsPositive rho.matrix rho.pos
  trace_eq_one := by
    rw [Phi.tracePreserving rho.matrix, rho.trace_eq_one]

variable {c : Type w}
variable [Fintype c] [DecidableEq c]

/-- The identity channel on an arbitrary finite system, realized as a
single-Kraus map with the identity operator as its sole Kraus operator. -/
def idChannel (a : Type u) [Fintype a] [DecidableEq a] : Channel a a where
  map := MatrixMap.ofKraus (fun (_ : Unit) => (1 : CMatrix a))
  completelyPositive := by
    rw [MatrixMap.IsCompletelyPositive, MatrixMap.choi_ofKraus]
    exact Matrix.posSemidef_sum Finset.univ (fun _ _ =>
      Matrix.posSemidef_vecMulVec_self_star
        (fun x : a × a => (1 : CMatrix a) x.2 x.1))
  tracePreserving := by
    intro X
    show (MatrixMap.ofKraus (fun (_ : Unit) => (1 : CMatrix a)) X).trace = X.trace
    simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp
  mapsPositive := MatrixMap.ofKraus_mapsPositive (fun (_ : Unit) => (1 : CMatrix a))

variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Product channel between tensor-product systems. Tensor products of channels
model parallel or block channels and are again completely positive
[HolevoGiovannetti2012QuantumChannels, arxive.tex:965-974]. -/
def prod (Phi : Channel a b) (Psi : Channel c d) : Channel (Prod a c) (Prod b d) where
  map := MatrixMap.kron Phi.map Psi.map
  completelyPositive :=
    MatrixMap.isCompletelyPositive_kron Phi.map Psi.map
      Phi.completelyPositive Psi.completelyPositive
  tracePreserving :=
    MatrixMap.isTracePreserving_kron Phi.map Psi.map
      Phi.tracePreserving Psi.tracePreserving
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (MatrixMap.kron Phi.map Psi.map)
      (MatrixMap.isCompletelyPositive_kron Phi.map Psi.map
        Phi.completelyPositive Psi.completelyPositive)

/-- The product channel acts componentwise on Kronecker products of matrices. -/
theorem prod_map_kronecker (Phi : Channel a b) (Psi : Channel c d)
    (X : CMatrix a) (Y : CMatrix c) :
    (prod Phi Psi).map (Matrix.kronecker X Y) =
      Matrix.kronecker (Phi.map X) (Psi.map Y) :=
  MatrixMap.kron_apply_kronecker Phi.map Psi.map X Y

/-- A product channel sends product states to product states. This derived lemma
follows from the product-channel action law and the product-state definition
[Wilde2011Qst, qit-notes.tex:7294-7299]. -/
theorem applyState_prod (Phi : Channel a b) (Psi : Channel c d)
    (rho : State a) (sigma : State c) :
    (Phi.prod Psi).applyState (rho.prod sigma) = (Phi.applyState rho).prod (Psi.applyState sigma) := by
  apply State.ext
  change (Phi.prod Psi).map (Matrix.kronecker rho.matrix sigma.matrix) =
    Matrix.kronecker (Phi.map rho.matrix) (Psi.map sigma.matrix)
  exact prod_map_kronecker Phi Psi rho.matrix sigma.matrix

end Channel

namespace State

variable {c : Type w} [Fintype c] [DecidableEq c]

end State

namespace Channel

variable (Phi : Channel a b)

end Channel

end

end QIT
end

/- QIT.Classical.Ensemble -/
section
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]

/-- A finite indexed ensemble of density states with a probability weight. -/
structure Ensemble (ι : Type u) (a : Type v) [Fintype ι] [Fintype a] [DecidableEq a] where
  /-- Nonnegative weights summing to one. -/
  probs : ι → ℝ≥0
  /-- The weights form a probability distribution. -/
  weights_sum : (∑ i, probs i) = 1
  /-- The density state at each index. -/
  states : ι → State a

namespace Ensemble

variable {E : Ensemble ι a}

/-- The average (mean) state of an ensemble, the convex combination weighted by `probs`. -/
def averageState (E : Ensemble ι a) : State a where
  matrix := ∑ i, (E.probs i) • (E.states i).matrix
  pos := by
    exact Matrix.posSemidef_sum Finset.univ fun i _ =>
      (E.states i).pos.smul (NNReal.coe_nonneg (E.probs i))
  trace_eq_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    rw [show (∑ i, E.probs i • ((E.states i).matrix.trace)) =
          (∑ i, E.probs i • (1 : ℂ)) from by
          congr 1; ext i; rw [(E.states i).trace_eq_one]]
    rw [Finset.sum_congr rfl fun i _ => (Algebra.algebraMap_eq_smul_one _).symm]
    rw [← map_sum (algebraMap ℝ≥0 ℂ) E.probs Finset.univ, E.weights_sum, map_one]

/-- The average state's matrix is the weighted sum of the member matrices. -/
@[simp]
theorem averageState_matrix (E : Ensemble ι a) :
    E.averageState.matrix = ∑ i, (E.probs i) • (E.states i).matrix := by
  rfl

end Ensemble

end

end QIT
end

/- QIT.Util.Matrix.PosSqrt -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The positive semidefinite square root of a finite complex matrix. -/
def psdSqrt (M : CMatrix a) : CMatrix a :=
  CFC.sqrt M

/-- The square root returned by `psdSqrt` is positive semidefinite. -/
theorem psdSqrt_pos (M : CMatrix a) :
    (psdSqrt M).PosSemidef := by
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

/-- The square root returned by `psdSqrt` is Hermitian. -/
theorem psdSqrt_isHermitian (M : CMatrix a) :
    (psdSqrt M).IsHermitian :=
  (psdSqrt_pos M).isHermitian

/-- `psdSqrt M` squares back to a positive semidefinite matrix `M`. -/
theorem psdSqrt_mul_self_of_posSemidef {M : CMatrix a} (hM : M.PosSemidef) :
    psdSqrt M * psdSqrt M = M := by
  simpa [psdSqrt, sq] using (CFC.sq_sqrt M hM.nonneg)

/-- The inverse square root of a Hermitian matrix on its support, extended by
zero on the kernel. For a positive-definite matrix this is the ordinary
`(·)^{-1/2}`; for a singular positive semidefinite matrix it acts as the
inverse square root on the range and annihilates the kernel.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
def psdInvSqrt {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : CMatrix a :=
  (hM.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal (fun i : a =>
      if 0 < hM.eigenvalues i
      then (↑(Real.rpow (hM.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
      else (0 : ℂ)) *
      star (hM.eigenvectorUnitary : CMatrix a)

/-- Internal: the sandwich `psdInvSqrt M * M * psdInvSqrt M`, for a positive
semidefinite `M`, equals `U * P * star U` where `P` is the diagonal mask that
is `1` on positive eigenvalues and `0` elsewhere — the spectral support
projector of `M`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_eq
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i : a =>
          if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
  classical
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))
  let R : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
    else (0 : ℂ))
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hspec : M = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hRLR : R * Λ * R = P := by
    show Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) *
        Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) =
      Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i then (1:ℂ) else 0)
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply]
      by_cases hi : 0 < hM.isHermitian.eigenvalues i
      · -- positive eigenvalue: λ^{-1/2} · λ · λ^{-1/2} = 1.
        simp only [hi, ↓reduceIte]
        have hprod : (↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) : ℂ) *
            ↑(hM.isHermitian.eigenvalues i) *
            ↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) = 1 := by
          have hreal : (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) *
              (hM.isHermitian.eigenvalues i) *
              (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) = 1 := by
            have hsum : (-(1:ℝ)/2) + -(1:ℝ)/2 = -1 := by ring
            rw [mul_right_comm, ← Real.rpow_add hi, hsum,
              Real.rpow_neg (le_of_lt hi), Real.rpow_one, inv_mul_cancel₀ (ne_of_gt hi)]
          exact_mod_cast hreal
        exact hprod
      · -- non-positive eigenvalue (hence zero by PSD): product is 0.
        have heig_nn : 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg i
        have heig_zero : hM.isHermitian.eigenvalues i = 0 := by linarith
        rw [heig_zero]
        simp
    · -- off-diagonal: a product of diagonal matrices is diagonal.
      simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
  -- `psdInvSqrt M hM.isHermitian` unfolds to `U * R * star U`.
  have hInvSqrt : psdInvSqrt M hM.isHermitian = U * R * star U := by
    simp only [psdInvSqrt, U, R]
  -- The sandwich, written with the unfolded pieces, collapses via the unitary
  -- identity `star U * U = 1` to `U * (R * Λ * R) * star U = U * P * star U`.
  have h1 : (U * R * star U) * (U * Λ * star U) = U * (R * Λ) * star U := by
    calc (U * R * star U) * (U * Λ * star U)
        = U * R * (star U * U) * Λ * star U := by noncomm_ring
      _ = U * R * 1 * Λ * star U := by rw [hU]
      _ = U * (R * Λ) * star U := by noncomm_ring
  have h2 : (U * (R * Λ) * star U) * (U * R * star U) = U * (R * Λ * R) * star U := by
    calc (U * (R * Λ) * star U) * (U * R * star U)
        = U * (R * Λ) * (star U * U) * R * star U := by noncomm_ring
      _ = U * (R * Λ) * 1 * R * star U := by rw [hU]
      _ = U * (R * Λ * R) * star U := by noncomm_ring
  -- Substitute the middle `M` via `hspec`, and the two `psdInvSqrt` flanks
  -- via `hInvSqrt`. The dependent motive (the `M` appears in `hM`'s type)
  -- defeats plain `rw`, so finish by `simp only` with the rewriting lemmas
  -- alone (no `let` expansion, which would loop), then close by `rfl`.
  have key : psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian
      = U * P * star U := by
    simp only [hInvSqrt, hspec, h1, h2, hRLR]
  exact key

end

end QIT
end

/- QIT.States.PosSqrt -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State

/-- The positive semidefinite square-root matrix of a density state. -/
def sqrtMatrix (rho : State a) : CMatrix a :=
  psdSqrt rho.matrix

/-- A state's square-root matrix is Hermitian. -/
theorem sqrtMatrix_isHermitian (rho : State a) :
    rho.sqrtMatrix.IsHermitian :=
  psdSqrt_isHermitian rho.matrix

/-- A state's square-root matrix squares back to the state's density matrix. -/
@[simp]
theorem sqrtMatrix_mul_self (rho : State a) :
    rho.sqrtMatrix * rho.sqrtMatrix = rho.matrix :=
  psdSqrt_mul_self_of_posSemidef rho.pos

end State

end

end QIT
end

/- QIT.States.TraceNorm.Distance -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M). -/
def traceNorm (M : CMatrix a) : ℝ :=
  (psdSqrt (Mᴴ * M)).trace.re

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : CMatrix a) : 0 ≤ traceNorm M := by
  rw [traceNorm]
  have h : 0 ≤ (psdSqrt (Matrix.conjTranspose M * M)).trace :=
    Matrix.PosSemidef.trace_nonneg (psdSqrt_pos (Matrix.conjTranspose M * M))
  have hre := (Complex.nonneg_iff.mp h).1
  simpa using hre

namespace State

end State

end

end QIT
end

/- QIT.Classical.CQState -/
section
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble

/-- The classical-quantum state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x. -/
def cqState (E : Ensemble ι a) : State (Prod ι a) where
  matrix := ∑ x, (E.probs x) • Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix
  pos := by
    exact Matrix.posSemidef_sum Finset.univ fun x _ =>
      ((posSemidef_single x).kronecker (E.states x).pos).smul (NNReal.coe_nonneg (E.probs x))
  trace_eq_one := by
    have hkr : ∀ x, (Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix).trace =
        (Matrix.single x x (1 : ℂ)).trace * (E.states x).matrix.trace := fun x =>
      Matrix.trace_kronecker _ _
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    rw [Finset.sum_congr rfl fun x _ => by rw [hkr x, trace_single_one, if_pos rfl, one_mul,
      (E.states x).trace_eq_one]]
    rw [Finset.sum_congr rfl fun x _ => (Algebra.algebraMap_eq_smul_one _).symm]
    rw [← map_sum (algebraMap ℝ≥0 ℂ) E.probs Finset.univ, E.weights_sum, map_one]

/-- The cq state's matrix is the weighted Kronecker sum. -/
@[simp]
theorem cqState_matrix (E : Ensemble ι a) :
    E.cqState.matrix =
      ∑ x, (E.probs x) • Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix := by
  rfl

/-- Tracing out the classical register gives the ensemble's average state. -/
theorem partialTraceA_cqState (E : Ensemble ι a) :
    partialTraceA (E.cqState.matrix) = E.averageState.matrix := by
  ext j j'
  simp only [cqState_matrix, averageState_matrix, partialTraceA, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      fun x _ hx => by
        simp only [Matrix.single_apply, hx, ite_false, and_self_iff, ite_false, zero_mul,
          smul_zero]]
  simp only [Matrix.single_apply, and_self_iff, ite_true, one_mul]

/-- The quantum marginal of an ensemble cq-state is the ensemble average state. -/
theorem cqState_marginalB_eq_averageState (E : Ensemble ι a) :
    E.cqState.marginalB = E.averageState := by
  apply State.ext
  exact partialTraceA_cqState E

end Ensemble

namespace Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- Extract the `(x, x')` classical block of a matrix on a classical-quantum product. -/
def block (X : CMatrix (Prod ι a)) (x x' : ι) : CMatrix a := fun i j => X (x, i) (x', j)

/-- Reconstruct a block-diagonal classical-quantum matrix from quantum blocks. -/
def blockDiagonal (blocks : ι → CMatrix a) : CMatrix (Prod ι a) :=
  ∑ x, Matrix.kronecker (Matrix.single x x (1 : ℂ)) (blocks x)

/-- Extracting a diagonal block from a block-diagonal matrix recovers that block. -/
@[simp]
theorem blockDiagonal_block_self (blocks : ι → CMatrix a) (x : ι) :
    block (blockDiagonal blocks) x x = blocks x := by
  ext i j
  simp only [block, blockDiagonal, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      fun y _ hy => by
        have hz : Matrix.single y y (1 : ℂ) x x = 0 := by
          rw [Matrix.single_apply, if_neg fun hyy => hy hyy.1]
        rw [hz, zero_mul]]
  simp only [Matrix.single_apply, and_self_iff, ite_true, one_mul]

/-- Off-diagonal classical blocks of a block-diagonal matrix vanish. -/
@[simp]
theorem blockDiagonal_block_ne (blocks : ι → CMatrix a) {x x' : ι} (h : x ≠ x') :
    block (blockDiagonal blocks) x x' = 0 := by
  ext i j
  simp only [block, blockDiagonal, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hz : Matrix.single y y (1 : ℂ) x x' = 0 := by
    rw [Matrix.single_apply, if_neg fun hyy => h (hyy.1.symm.trans hyy.2)]
  rw [hz, zero_mul]

variable [Fintype a] [DecidableEq a]

/-- The cq-state matrix is reconstructed from the weighted diagonal quantum blocks. -/
theorem cqState_eq_blockDiagonal (E : Ensemble ι a) :
    E.cqState.matrix = blockDiagonal fun x => (E.probs x : ℂ) • (E.states x).matrix := by
  ext xi xj
  simp only [Ensemble.cqState_matrix, blockDiagonal, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Algebra.smul_def]
  rw [show (algebraMap ℝ≥0 ℂ) (E.probs x) = (E.probs x : ℂ) by rfl]
  ring

/-- The `(x, x)` block of a cq-state is the weighted quantum state for `x`. -/
@[simp]
theorem cqState_block_self (E : Ensemble ι a) (x : ι) :
    block E.cqState.matrix x x = (E.probs x : ℂ) • (E.states x).matrix := by
  rw [cqState_eq_blockDiagonal]
  exact blockDiagonal_block_self (fun y => (E.probs y : ℂ) • (E.states y).matrix) x

/-- Distinct classical labels have zero off-diagonal cq-state blocks. -/
@[simp]
theorem cqState_block_ne (E : Ensemble ι a) {x x' : ι} (h : x ≠ x') :
    block E.cqState.matrix x x' = 0 := by
  rw [cqState_eq_blockDiagonal]
  exact blockDiagonal_block_ne (fun y => (E.probs y : ℂ) • (E.states y).matrix) h

end Classical

end

end QIT
end

/- QIT.Core.Pure -/
section
open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

variable {a : Type u}

/-- The rank-one matrix kernel `|ψ⟩⟨ψ|` associated to an amplitude vector. -/
def rankOneMatrix (ψ : a -> ℂ) : CMatrix a :=
  Matrix.vecMulVec ψ (fun i => star (ψ i))

@[simp]
theorem rankOneMatrix_apply (ψ : a -> ℂ) (i j : a) :
    rankOneMatrix ψ i j = ψ i * star (ψ j) := by
  simp [rankOneMatrix, Matrix.vecMulVec_apply]

variable [Fintype a]

/-- The rank-one kernel is positive semidefinite. -/
theorem rankOneMatrix_pos (ψ : a -> ℂ) :
    (rankOneMatrix ψ).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star ψ

variable [DecidableEq a]

/-- A pure vector is an amplitude vector whose rank-one kernel has trace one. -/
structure PureVector (a : Type u) [Fintype a] [DecidableEq a] where
  amp : a -> ℂ
  trace_rankOne_eq_one : (rankOneMatrix amp).trace = 1

namespace PureVector

variable (ψ : PureVector a)

/-- The state represented by a trace-normalized pure vector. -/
def state : State a where
  matrix := rankOneMatrix ψ.amp
  pos := rankOneMatrix_pos ψ.amp
  trace_eq_one := ψ.trace_rankOne_eq_one

@[simp]
theorem state_matrix :
    ψ.state.matrix = rankOneMatrix ψ.amp :=
  rfl

@[simp]
theorem state_matrix_apply (i j : a) :
    ψ.state.matrix i j = ψ.amp i * star (ψ.amp j) := by
  simp [state]

/-- Relabel a normalized pure vector along a finite basis equivalence. -/
def reindex {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) : PureVector β where
  amp := fun j => ψ.amp (e.symm j)
  trace_rankOne_eq_one := by
    calc
      (rankOneMatrix (fun j : β => ψ.amp (e.symm j))).trace =
          ∑ j : β, ψ.amp (e.symm j) * star (ψ.amp (e.symm j)) := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = ∑ i : a, ψ.amp i * star (ψ.amp i) := by
            refine Fintype.sum_equiv e.symm
              (fun j : β => ψ.amp (e.symm j) * star (ψ.amp (e.symm j)))
              (fun i : a => ψ.amp i * star (ψ.amp i)) ?_
            intro j
            simp
      _ = (rankOneMatrix ψ.amp).trace := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = 1 := ψ.trace_rankOne_eq_one

/-- Relabeling a pure vector and then forming its state agrees with relabeling
the associated rank-one state. -/
theorem reindex_state {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) :
    (ψ.reindex e).state = ψ.state.reindex e := by
  apply State.ext
  ext i j
  simp [State.reindex, PureVector.reindex, PureVector.state, rankOneMatrix_apply]

variable {b : Type v} [Fintype b] [DecidableEq b]

end PureVector

end

end QIT
end

/- QIT.Util.SDP.HermitianPSDTraceDuality -/
section
open scoped ComplexOrder MatrixOrder
open Matrix Complex

namespace QIT

universe u

noncomputable section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The trace product of two PSD matrices is nonnegative in real part. -/
theorem cMatrix_trace_mul_posSemidef_re_nonneg {A B : CMatrix n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  let S := psdSqrt A
  have hpsd : (S * B * S).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S
    dsimp [S] at h
    rw [psdSqrt_isHermitian A] at h
    exact h
  have htrace : 0 ≤ (S * B * S).trace :=
    Matrix.PosSemidef.trace_nonneg hpsd
  have hEq : (A * B).trace = (S * B * S).trace := by
    have hsqrt : S * S = A := by
      simpa [S] using psdSqrt_mul_self_of_posSemidef hA
    rw [← hsqrt]
    calc
      ((S * S) * B).trace = (S * (S * B)).trace := by
        rw [Matrix.mul_assoc]
      _ = ((S * B) * S).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (S * B * S).trace := by
        rw [Matrix.mul_assoc]
  rw [hEq]
  exact htrace.1

/-- Positive trace functionals preserve Loewner inequalities. -/
public theorem cMatrix_trace_mul_le_of_le_posSemidef_left
    {A B W : CMatrix n} (hW : W.PosSemidef) (hAB : A ≤ B) :
    ((W * A).trace).re ≤ ((W * B).trace).re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ ((W * (B - A)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hW hdiff
  have htrace :
      ((W * (B - A)).trace).re =
        ((W * B).trace).re - ((W * A).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [htrace] at hnonneg
  linarith

namespace HermitianMatrix

end HermitianMatrix

namespace HermitianMatrix

end HermitianMatrix

end

end QIT
end

/- QIT.States.Purification.GramFacts -/
section
namespace QIT

noncomputable section

namespace LinearMap

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Equal target-side Gram operators give equal inner products between adjoint
images. This is the inner-product preservation fact used to build the partial
isometry between adjoint ranges. -/
theorem adjoint_inner_adjoint_of_comp_adjoint_eq
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) (y z : F) :
    inner ℂ (T₁.adjoint y) (T₁.adjoint z) =
      inner ℂ (T₂.adjoint y) (T₂.adjoint z) := by
  calc
    inner ℂ (T₁.adjoint y) (T₁.adjoint z) = inner ℂ y (T₁ (T₁.adjoint z)) := by
      rw [LinearMap.adjoint_inner_left]
    _ = inner ℂ y ((T₁.comp T₁.adjoint) z) := rfl
    _ = inner ℂ y ((T₂.comp T₂.adjoint) z) := by rw [hGram]
    _ = inner ℂ y (T₂ (T₂.adjoint z)) := rfl
    _ = inner ℂ (T₂.adjoint y) (T₂.adjoint z) := by
      rw [LinearMap.adjoint_inner_left]

/-- Equal target-side Gram operators give equal kernels for the adjoint maps.
This is the representative-independence fact used by the next partial-isometry
leaf. -/
theorem ker_adjoint_eq_of_comp_adjoint_eq
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) :
    LinearMap.ker T₁.adjoint = LinearMap.ker T₂.adjoint := by
  calc
    LinearMap.ker T₁.adjoint = LinearMap.ker (T₁.comp T₁.adjoint) := by
      rw [LinearMap.ker_self_comp_adjoint]
    _ = LinearMap.ker (T₂.comp T₂.adjoint) := by rw [hGram]
    _ = LinearMap.ker T₂.adjoint := by
      rw [LinearMap.ker_self_comp_adjoint]

end LinearMap

end

end QIT
end

/- QIT.States.Purification.PartialIsometry -/
section
namespace QIT

noncomputable section

namespace LinearMap

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The underlying linear map on adjoint ranges used to bundle
`adjointRangeIsometry`. -/
def adjointRangeMap
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) :
    LinearMap.range T₁.adjoint →ₗ[ℂ] LinearMap.range T₂.adjoint where
  toFun x := ⟨T₂.adjoint (Classical.choose x.property),
    LinearMap.mem_range_self T₂.adjoint (Classical.choose x.property)⟩
  map_add' x y := by
    apply Subtype.ext
    let sx : F := Classical.choose x.property
    let sy : F := Classical.choose y.property
    let sxy : F := Classical.choose (x + y).property
    have hsx : T₁.adjoint sx = x := Classical.choose_spec x.property
    have hsy : T₁.adjoint sy = y := Classical.choose_spec y.property
    have hsxy : T₁.adjoint sxy = x + y := Classical.choose_spec (x + y).property
    have hker : sxy - (sx + sy) ∈ LinearMap.ker T₁.adjoint := by
      rw [LinearMap.mem_ker]
      calc
        T₁.adjoint (sxy - (sx + sy)) =
            T₁.adjoint sxy - (T₁.adjoint sx + T₁.adjoint sy) := by simp
        _ = ↑(x + y) - (↑x + ↑y) := by
          rw [hsxy, hsx, hsy]
          rw [show ((x + y : LinearMap.range T₁.adjoint) : E₁) = (x : E₁) + y by rfl]
        _ = 0 := by simp
    have hker₂ : sxy - (sx + sy) ∈ LinearMap.ker T₂.adjoint := by
      rwa [ker_adjoint_eq_of_comp_adjoint_eq hGram] at hker
    have hzero : T₂.adjoint (sxy - (sx + sy)) = 0 := LinearMap.mem_ker.mp hker₂
    have hdiff : T₂.adjoint sxy - (T₂.adjoint sx + T₂.adjoint sy) = 0 := by
      simpa using hzero
    change T₂.adjoint sxy = T₂.adjoint sx + T₂.adjoint sy
    exact sub_eq_zero.mp hdiff
  map_smul' c x := by
    apply Subtype.ext
    let sx : F := Classical.choose x.property
    let scx : F := Classical.choose (c • x).property
    have hsx : T₁.adjoint sx = x := Classical.choose_spec x.property
    have hscx : T₁.adjoint scx = c • x := Classical.choose_spec (c • x).property
    have hker : scx - c • sx ∈ LinearMap.ker T₁.adjoint := by
      rw [LinearMap.mem_ker]
      calc
        T₁.adjoint (scx - c • sx) = T₁.adjoint scx - c • T₁.adjoint sx := by simp
        _ = ↑(c • x) - c • ↑x := by
          rw [hscx, hsx]
          rw [show ((c • x : LinearMap.range T₁.adjoint) : E₁) = c • (x : E₁) by rfl]
        _ = 0 := by simp
    have hker₂ : scx - c • sx ∈ LinearMap.ker T₂.adjoint := by
      rwa [ker_adjoint_eq_of_comp_adjoint_eq hGram] at hker
    have hzero : T₂.adjoint (scx - c • sx) = 0 := LinearMap.mem_ker.mp hker₂
    have hdiff : T₂.adjoint scx - c • T₂.adjoint sx = 0 := by
      simpa using hzero
    change T₂.adjoint scx = c • T₂.adjoint sx
    exact sub_eq_zero.mp hdiff

/-- Equal target-side Gram operators identify the adjoint ranges by a linear
isometry sending `T₁.adjoint y` to `T₂.adjoint y`. -/
def adjointRangeIsometry
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) :
    LinearMap.range T₁.adjoint →ₗᵢ[ℂ] LinearMap.range T₂.adjoint :=
  (adjointRangeMap hGram).isometryOfInner <| by
    intro x y
    let sx : F := Classical.choose x.property
    let sy : F := Classical.choose y.property
    have hsx : T₁.adjoint sx = x := Classical.choose_spec x.property
    have hsy : T₁.adjoint sy = y := Classical.choose_spec y.property
    calc
      inner ℂ (adjointRangeMap hGram x) (adjointRangeMap hGram y) =
          inner ℂ (T₂.adjoint sx) (T₂.adjoint sy) := by
        change inner ℂ (T₂.adjoint (Classical.choose x.property))
          (T₂.adjoint (Classical.choose y.property)) =
            inner ℂ (T₂.adjoint sx) (T₂.adjoint sy)
        rfl
      _ = inner ℂ (T₁.adjoint sx) (T₁.adjoint sy) :=
          (adjoint_inner_adjoint_of_comp_adjoint_eq hGram sx sy).symm
      _ = inner ℂ x y := by rw [hsx, hsy, Submodule.coe_inner]

/-- The adjoint-range isometry applies to a canonical adjoint representative
by replacing `T₁.adjoint` with `T₂.adjoint`. -/
theorem adjointRangeIsometry_apply_adjoint
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint) (y : F) :
    adjointRangeIsometry hGram ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩ =
      ⟨T₂.adjoint y, LinearMap.mem_range_self T₂.adjoint y⟩ := by
  apply Subtype.ext
  let sy : F := Classical.choose (LinearMap.mem_range_self T₁.adjoint y)
  have hsy : T₁.adjoint sy = T₁.adjoint y :=
    Classical.choose_spec (LinearMap.mem_range_self T₁.adjoint y)
  have hker : sy - y ∈ LinearMap.ker T₁.adjoint := by
    rw [LinearMap.mem_ker]
    simp [hsy]
  have hker₂ : sy - y ∈ LinearMap.ker T₂.adjoint := by
    rwa [ker_adjoint_eq_of_comp_adjoint_eq hGram] at hker
  have hzero : T₂.adjoint (sy - y) = 0 := LinearMap.mem_ker.mp hker₂
  have hdiff : T₂.adjoint sy - T₂.adjoint y = 0 := by
    simpa using hzero
  change ↑(adjointRangeIsometry hGram ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩) =
    T₂.adjoint y
  simp only [adjointRangeIsometry, LinearMap.coe_isometryOfInner, adjointRangeMap]
  change T₂.adjoint sy = T₂.adjoint y
  exact sub_eq_zero.mp hdiff

end LinearMap

end

end QIT
end

/- QIT.States.Purification.ReferenceExtension -/
section
namespace QIT

noncomputable section

namespace LinearIsometry

open Module

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]

/-- A finite-dimensional complex inner-product space embeds isometrically into
any finite-dimensional complex inner-product space of at least the same
dimension. -/
private def ofFinrankLE
    (hfin : finrank ℂ E₁ ≤ finrank ℂ E₂) :
    E₁ →ₗᵢ[ℂ] E₂ := by
  classical
  let b₁ := stdOrthonormalBasis ℂ E₁
  let b₂ := stdOrthonormalBasis ℂ E₂
  let f : E₁ →ₗ[ℂ] E₂ := b₁.toBasis.constr ℂ fun i => b₂ (Fin.castLE hfin i)
  have hf : Orthonormal ℂ (f ∘ b₁.toBasis) := by
    rw [show f ∘ b₁.toBasis = fun i : Fin (finrank ℂ E₁) => b₂ (Fin.castLE hfin i) by
      funext i
      simp [f, b₁]]
    exact b₂.orthonormal.comp (Fin.castLE hfin) (Fin.castLE_injective hfin)
  exact f.isometryOfOrthonormal b₁.orthonormal hf

/-- Extend a subspace isometry into a larger finite-dimensional target space.

This is the reference-side extension step used after constructing the partial
isometry between adjoint ranges. It does not mention matrices or
purifications. -/
theorem exists_extension_of_finrank_le
    (S : Submodule ℂ E₁) (U : S →ₗᵢ[ℂ] E₂)
    (hfin : finrank ℂ E₁ ≤ finrank ℂ E₂) :
    ∃ V : E₁ →ₗᵢ[ℂ] E₂, ∀ x : S, V x = U x := by
  classical
  let LS : Submodule ℂ E₂ := LinearMap.range U.toLinearMap
  have hLS : finrank ℂ LS = finrank ℂ S :=
    LinearMap.finrank_range_of_inj U.injective
  have hperp : finrank ℂ Sᗮ ≤ finrank ℂ LSᗮ := by
    calc
      finrank ℂ Sᗮ = finrank ℂ E₁ - finrank ℂ S := by
        simp only [← S.finrank_add_finrank_orthogonal, add_tsub_cancel_left]
      _ ≤ finrank ℂ E₂ - finrank ℂ S := Nat.sub_le_sub_right hfin _
      _ = finrank ℂ E₂ - finrank ℂ LS := by rw [hLS]
      _ = finrank ℂ LSᗮ := by
        simp only [← LS.finrank_add_finrank_orthogonal, add_tsub_cancel_left]
  let E : Sᗮ →ₗᵢ[ℂ] LSᗮ := ofFinrankLE hperp
  let L3 : Sᗮ →ₗᵢ[ℂ] E₂ := LSᗮ.subtypeₗᵢ.comp E
  have : CompleteSpace S := FiniteDimensional.complete ℂ S
  have : CompleteSpace E₁ := FiniteDimensional.complete ℂ E₁
  let p1 := S.orthogonalProjectionOnto.toLinearMap
  let p2 := Sᗮ.orthogonalProjectionOnto.toLinearMap

  let M : E₁ →ₗ[ℂ] E₂ := U.toLinearMap.comp p1 + L3.toLinearMap.comp p2
  have M_norm_map : ∀ x : E₁, ‖M x‖ = ‖x‖ := by
    intro x
    have Mx_decomp : M x = U (p1 x) + L3 (p2 x) := by
      simp only [M, LinearMap.add_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    have Mx_orth : inner ℂ (U (p1 x)) (L3 (p2 x)) = 0 := by
      have Lp1x : U (p1 x) ∈ LS :=
        LinearMap.mem_range_self U.toLinearMap (p1 x)
      have Lp2x : L3 (p2 x) ∈ LSᗮ := by
        simp only [L3, LS, ← Submodule.range_subtype LSᗮ]
        exact LinearMap.mem_range_self LSᗮ.subtype (E (p2 x))
      exact Submodule.inner_right_of_mem_orthogonal Lp1x Lp2x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Submodule.norm_sq_eq_add_norm_sq_projection x S]
    simp only [sq, Mx_decomp]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (U (p1 x)) (L3 (p2 x)) Mx_orth]
    simp only [p1, p2, LinearIsometry.norm_map, ContinuousLinearMap.coe_coe]
  refine ⟨{ toLinearMap := M, norm_map' := M_norm_map }, ?_⟩
  intro s
  change M (s : E₁) = U s
  have hp1 : p1 (s : E₁) = s :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self s
  have hp2 : p2 (s : E₁) = 0 := by
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (K := Sᗮ) (by simp [Submodule.orthogonal_orthogonal, Submodule.coe_mem s])
  simp [M, hp1, hp2]

end LinearIsometry

namespace LinearMap

open Module

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Equal target-side Gram operators give a full-domain isometry sending
`T₁.adjoint y` to `T₂.adjoint y`. -/
theorem exists_isometry_apply_adjoint_of_comp_adjoint_eq
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint)
    (hfin : finrank ℂ E₁ ≤ finrank ℂ E₂) :
    ∃ V : E₁ →ₗᵢ[ℂ] E₂, ∀ y : F, V (T₁.adjoint y) = T₂.adjoint y := by
  classical
  let S : Submodule ℂ E₁ := LinearMap.range T₁.adjoint
  let U : S →ₗᵢ[ℂ] E₂ :=
    (LinearMap.range T₂.adjoint).subtypeₗᵢ.comp (adjointRangeIsometry hGram)
  obtain ⟨V, hV⟩ := LinearIsometry.exists_extension_of_finrank_le S U hfin
  refine ⟨V, ?_⟩
  intro y
  simpa [S, U, adjointRangeIsometry_apply_adjoint] using
    hV ⟨T₁.adjoint y, LinearMap.mem_range_self T₁.adjoint y⟩

end LinearMap

end

end QIT
end

/- QIT.States.Purification.Predicate -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

/-- A bipartite pure vector on `Prod r a` purifies a target state on `a`.

The first product factor `r` is the reference register. The predicate traces out
that first factor with `partialTraceA`, leaving the target system `a`. -/
def Purifies (Ψ : PureVector (Prod r a)) (ρ : State a) : Prop :=
  partialTraceA (a := r) (b := a) Ψ.state.matrix = ρ.matrix

/-- Unfold the purification predicate to the reference-trace convention. -/
@[simp]
theorem purifies_iff (Ψ : PureVector (Prod r a)) (ρ : State a) :
    Ψ.Purifies ρ ↔
      partialTraceA (a := r) (b := a) Ψ.state.matrix = ρ.matrix :=
  Iff.rfl

end PureVector

end

end QIT
end

/- QIT.States.Purification.ReferenceIsometry -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

/-- A matrix isometry from reference system `r₁` into reference system `r₂`.

The matrix has rows indexed by the output reference and columns indexed by the
input reference; the convention is `Vᴴ * V = 1`. -/
structure ReferenceIsometry (r₁ : Type u) (r₂ : Type v)
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] where
  matrix : Matrix r₂ r₁ Complex
  isometry : Matrix.conjTranspose matrix * matrix = 1

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

variable (V : ReferenceIsometry r₁ r₂)

/-- Entrywise orthonormal-column form of `Vᴴ * V = 1`. -/
theorem sum_mul_star (i j : r₁) :
    (Finset.univ.sum fun k : r₂ => V.matrix k i * star (V.matrix k j)) =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun V.isometry j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply, eq_comm, mul_comm] using h

variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]

/-- The reference-indexed block of a bipartite matrix at fixed target entries. -/
def targetBlock (X : CMatrix (Prod r₁ a)) (x y : a) : CMatrix r₁ :=
  fun i j => X (i, x) (j, y)

/-- Apply a reference isometry to the reference side of a bipartite matrix. -/
def applyMatrix (X : CMatrix (Prod r₁ a)) : CMatrix (Prod r₂ a) :=
  fun x y => (V.matrix * targetBlock X x.2 y.2 * Matrix.conjTranspose V.matrix) x.1 y.1

/-- The reference-indexed block of a bipartite matrix when the reference
register is the right product factor. -/
def rightBlock (X : CMatrix (Prod a r₁)) (x y : a) : CMatrix r₁ :=
  fun i j => X (x, i) (y, j)

/-- Apply a reference isometry to the right factor of a bipartite matrix.  This
is the input-first counterpart to `applyMatrix`, useful when a channel acts on
the left/input factor and the purifying reference is on the right. -/
def applyMatrixRight (X : CMatrix (Prod a r₁)) : CMatrix (Prod a r₂) :=
  fun x y => (V.matrix * rightBlock X x.1 y.1 * Matrix.conjTranspose V.matrix) x.2 y.2

/-- Apply a reference isometry to the reference side of a bipartite amplitude. -/
def applyAmp (ψ : Prod r₁ a -> Complex) : Prod r₂ a -> Complex :=
  fun x => V.matrix.mulVec (fun i : r₁ => ψ (i, x.2)) x.1

/-- Apply a reference isometry to the right factor of a bipartite amplitude. -/
def applyAmpRight (ψ : Prod a r₁ -> Complex) : Prod a r₂ -> Complex :=
  fun x => V.matrix.mulVec (fun i : r₁ => ψ (x.1, i)) x.2

/-- Applying a reference isometry to amplitudes matches conjugating the rank-one matrix. -/
theorem rankOne_applyAmp (ψ : Prod r₁ a -> Complex) :
    rankOneMatrix (V.applyAmp ψ) = V.applyMatrix (rankOneMatrix ψ) := by
  ext x y
  simp [rankOneMatrix, applyAmp, applyMatrix, targetBlock, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Applying a right-reference isometry to amplitudes matches conjugating the
right reference blocks of the rank-one matrix. -/
theorem rankOne_applyAmpRight (ψ : Prod a r₁ -> Complex) :
    rankOneMatrix (V.applyAmpRight ψ) = V.applyMatrixRight (rankOneMatrix ψ) := by
  ext x y
  simp [rankOneMatrix, applyAmpRight, applyMatrixRight, rightBlock, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Conjugating a reference block by an isometry preserves its trace. -/
theorem trace_apply_block (B : CMatrix r₁) :
    (V.matrix * B * Matrix.conjTranspose V.matrix).trace = B.trace := by
  rw [Matrix.trace_mul_cycle, V.isometry, Matrix.one_mul]

/-- Applying a reference isometry does not change the target marginal. -/
theorem partialTraceA_applyMatrix (X : CMatrix (Prod r₁ a)) :
    partialTraceA (a := r₂) (b := a) (V.applyMatrix X) =
      partialTraceA (a := r₁) (b := a) X := by
  ext x y
  exact V.trace_apply_block (targetBlock X x y)

/-- Tracing out the left factor after a right-reference isometry conjugates the
right marginal by the isometry. -/
theorem partialTraceA_applyMatrixRight [Fintype a] (X : CMatrix (Prod a r₁)) :
    partialTraceA (a := a) (b := r₂) (V.applyMatrixRight X) =
      V.matrix * partialTraceA (a := a) (b := r₁) X * Matrix.conjTranspose V.matrix := by
  ext x y
  simp [partialTraceA, applyMatrixRight, rightBlock, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- Apply a reference isometry to a bipartite pure vector. -/
def applyPureVector [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod r₁ a)) :
    PureVector (Prod r₂ a) where
  amp := V.applyAmp Ψ.amp
  trace_rankOne_eq_one := by
    have h := congrArg Matrix.trace (V.partialTraceA_applyMatrix (rankOneMatrix Ψ.amp))
    rw [partialTraceA_trace, partialTraceA_trace] at h
    rw [V.rankOne_applyAmp Ψ.amp, h, Ψ.trace_rankOne_eq_one]

/-- The amplitude of `applyPureVector` unfolds to `applyAmp`. -/
theorem applyPureVector_amp [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod r₁ a)) :
    (V.applyPureVector Ψ).amp = V.applyAmp Ψ.amp :=
  rfl

/-- Apply a reference isometry to the right factor of a bipartite pure vector. -/
def applyPureVectorRight [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod a r₁)) :
    PureVector (Prod a r₂) :=
  (V.applyPureVector (Ψ.reindex (Equiv.prodComm a r₁))).reindex (Equiv.prodComm r₂ a)

/-- Right-reference pure-vector action matches `applyMatrixRight` on states. -/
theorem rankOne_applyPureVectorRight [Fintype a] [DecidableEq a]
    (Ψ : PureVector (Prod a r₁)) :
    (V.applyPureVectorRight Ψ).state.matrix = V.applyMatrixRight Ψ.state.matrix := by
  rw [PureVector.state_matrix, PureVector.state_matrix]
  exact V.rankOne_applyAmpRight Ψ.amp

/-- A reference isometry preserves the target state purified by a pure vector. -/
theorem applyPureVector_purifies [Fintype a] [DecidableEq a]
    {Ψ : PureVector (Prod r₁ a)} {ρ : State a} (hΨ : Ψ.Purifies ρ) :
    (V.applyPureVector Ψ).Purifies ρ := by
  rw [PureVector.purifies_iff]
  rw [PureVector.state_matrix]
  change partialTraceA (a := r₂) (b := a) (rankOneMatrix (V.applyAmp Ψ.amp)) = ρ.matrix
  rw [V.rankOne_applyAmp]
  rw [V.partialTraceA_applyMatrix]
  exact hΨ

variable {r₃ : Type*} {r₄ : Type*}
variable [Fintype r₃] [DecidableEq r₃] [Fintype r₄] [DecidableEq r₄]

/-- Embed a reference register as the right summand of an enlarged reference
register. This is the finite-dimensional padding used when Uhlmann's theorem
needs a sufficiently large reference space. -/
def sumInr (extra : Type*) [Fintype extra] [DecidableEq extra]
    (r : Type*) [Fintype r] [DecidableEq r] :
    ReferenceIsometry r (Sum extra r) where
  matrix := fun x i =>
    match x with
    | Sum.inl _ => 0
    | Sum.inr j => if j = i then 1 else 0
  isometry := by
    classical
    ext i j
    -- Same 4.34 entrywise bridge as `ofInjective`: pre-digest the entrywise
    -- layer with `show`, then C-level `if`-algebra.
    refine (Matrix.mul_apply ..).trans ?_
    show (∑ k : Sum extra r, (starRingEnd ℂ)
            (match k with
             | Sum.inl _ => (0:ℂ)
             | Sum.inr j' => if j' = i then 1 else 0)
          * (match k with
             | Sum.inl _ => (0:ℂ)
             | Sum.inr j' => if j' = j then 1 else 0)) =
        (1 : Matrix _ _ ℂ) i j
    simp [Matrix.one_apply, eq_comm]

end ReferenceIsometry

end

end QIT
end

/- QIT.States.Purification.GramFactorization -/
section
namespace QIT

noncomputable section

namespace LinearMap

open Module

variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Equal target-side Gram operators factor the second map through the adjoint
of a full-domain isometry. -/
theorem exists_comp_adjoint_eq_of_comp_adjoint_eq
    {T₁ : E₁ →ₗ[ℂ] F} {T₂ : E₂ →ₗ[ℂ] F}
    (hGram : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint)
    (hfin : finrank ℂ E₁ ≤ finrank ℂ E₂) :
    ∃ U : E₁ →ₗᵢ[ℂ] E₂, T₂ = T₁.comp U.adjoint := by
  obtain ⟨U, hU⟩ :=
    exists_isometry_apply_adjoint_of_comp_adjoint_eq (T₁ := T₁) (T₂ := T₂) hGram hfin
  refine ⟨U, ?_⟩
  have hAdj : U.toLinearMap.comp T₁.adjoint = T₂.adjoint := by
    ext y
    exact hU y
  have h := congrArg LinearMap.adjoint hAdj
  simpa using h.symm

end LinearMap

namespace ReferenceIsometry

open Module

variable {a r₁ r₂ : Type*}
variable [Fintype a] [DecidableEq a]
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]

/-- Equal target-row Gram matrices give a reference-side matrix isometry
factoring the second amplitude matrix through the first. -/
theorem exists_eq_mul_transpose_of_mul_conjTranspose_eq
    (A : Matrix a r₁ ℂ) (B : Matrix a r₂ ℂ)
    (hGram : A * Matrix.conjTranspose A = B * Matrix.conjTranspose B)
    (hcard : Fintype.card r₁ ≤ Fintype.card r₂) :
    ∃ V : ReferenceIsometry r₁ r₂, B = A * Matrix.transpose V.matrix := by
  classical
  let T₁ : EuclideanSpace ℂ r₁ →ₗ[ℂ] EuclideanSpace ℂ a := A.toEuclideanLin
  let T₂ : EuclideanSpace ℂ r₂ →ₗ[ℂ] EuclideanSpace ℂ a := B.toEuclideanLin
  have hGramLin : T₁.comp T₁.adjoint = T₂.comp T₂.adjoint := by
    dsimp [T₁, T₂]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint B]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul] using
      congrArg Matrix.toEuclideanLin hGram
  have hfin :
      finrank ℂ (EuclideanSpace ℂ r₁) ≤ finrank ℂ (EuclideanSpace ℂ r₂) := by
    simpa [finrank_euclideanSpace] using hcard
  obtain ⟨U, hU⟩ :=
    LinearMap.exists_comp_adjoint_eq_of_comp_adjoint_eq (T₁ := T₁) (T₂ := T₂)
      hGramLin hfin
  let M : Matrix r₂ r₁ ℂ := Matrix.toEuclideanLin.symm U.toLinearMap
  have hMlin : M.toEuclideanLin = U.toLinearMap := by
    simp [M]
  have hMadj : Matrix.toEuclideanLin (Matrix.conjTranspose M) = U.adjoint := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hMlin]
  have hunitM : Matrix.conjTranspose M * M = 1 := by
    have hunitLin : (Matrix.conjTranspose M).toEuclideanLin.comp M.toEuclideanLin =
        (LinearMap.id : EuclideanSpace ℂ r₁ →ₗ[ℂ] EuclideanSpace ℂ r₁) := by
      simp [hMlin, hMadj]
    apply Matrix.toEuclideanLin.injective
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul, Matrix.toLpLin_one] using hunitLin
  let V : ReferenceIsometry r₁ r₂ :=
    { matrix := M.map star
      isometry := by
        ext i j
        have h := congrFun (congrFun hunitM j) i
        simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply, Matrix.map_apply, eq_comm,
          Finset.mul_sum, mul_comm] using h }
  refine ⟨V, ?_⟩
  apply Matrix.toEuclideanLin.injective
  have htarget : B.toEuclideanLin = (A * Matrix.conjTranspose M).toEuclideanLin := by
    calc
      B.toEuclideanLin = A.toEuclideanLin.comp U.adjoint := by simpa [T₁, T₂] using hU
      _ = A.toEuclideanLin.comp (Matrix.conjTranspose M).toEuclideanLin := by rw [hMadj]
      _ = (A * Matrix.conjTranspose M).toEuclideanLin := by
        rw [Matrix.toLpLin_mul]
  -- 4.34: with `Matrix.of`/`Matrix.map` no longer definitionally exposed, the
  -- closing match of the original simpa fails on the un-fused
  -- `(Matrix.of f).map star` normal form. Fuse `map` over `of` explicitly
  -- (proved entrywise) so the two endpoints meet syntactically.
  have hfuse : (Matrix.of fun x y => M y x).map (starRingEnd ℂ) =
      Matrix.of fun x y => (starRingEnd ℂ) (M y x) := by
    ext i j
    simp [Matrix.map_apply]
  simpa [V, Matrix.conjTranspose, Matrix.transpose, hfuse] using htarget

end ReferenceIsometry

end

end QIT
end

/- QIT.States.Purification.ReferenceUnitary -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

/-- A unitary acting on a finite purifying reference register. -/
structure ReferenceUnitary (r : Type u) [Fintype r] [DecidableEq r] where
  matrix : Matrix.unitaryGroup r Complex

namespace ReferenceUnitary

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r]

variable (U : ReferenceUnitary r)

/-- A reference unitary is, in particular, a reference isometry on the same register. -/
def toReferenceIsometry : ReferenceIsometry r r where
  matrix := U.matrix
  isometry := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U.matrix

variable [Fintype a] [DecidableEq a]

/-- Apply a reference unitary to the reference side of a bipartite pure vector. -/
def applyPureVector (Ψ : PureVector (Prod r a)) : PureVector (Prod r a) :=
  U.toReferenceIsometry.applyPureVector Ψ

end ReferenceUnitary

namespace PureVector

variable {a : Type u}
variable [Fintype a] [DecidableEq a]

/-- Bra-ket overlap of two pure vectors, using the convention `⟨Ψ|Φ⟩`. -/
def overlap (Ψ Φ : PureVector a) : ℂ :=
  ∑ i, star (Ψ.amp i) * Φ.amp i

/-- Squared magnitude of the pure-vector overlap. -/
def overlapSq (Ψ Φ : PureVector a) : ℝ :=
  Complex.normSq (Ψ.overlap Φ)

/-- The squared overlap definition unfolds to `Complex.normSq`. -/
theorem overlapSq_eq_normSq (Ψ Φ : PureVector a) :
    Ψ.overlapSq Φ = Complex.normSq (Ψ.overlap Φ) :=
  rfl

end PureVector

end

end QIT
end


