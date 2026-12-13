-- Prove2me | Definitions.hex_1e.hex_83.Def_DVQuantum
-- name    : DVQuantum
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:33:22.192475+00:00
-- url     : https://prove2.me/theorems/1e83914a-87c9-57e5-afb4-73248b4c002b
-- title:
--   Finite measurement channels and entropy identities
-- statement:
--   A finite positive operator valued measure defines a classical output channel. The entropy identities cover products, classical flags and mixtures, including the Shannon upper bound on the entropy of a mixture. The spectral trace power is multiplicative on positive tensor factors.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. QuAIR, Lean-QIT, revision c1d59b133b56e3d79efb11ee46a728d290f761f5 with updates from 8a931d4bda61ba503cfc0728704cfef5dedf2cff, Apache-2.0. Source modules include QIT.Util.Matrix, QIT.Core.State, QIT.States.TraceNorm.Distance, QIT.Classical.CQState.

import Definitions.hex_29.hex_41.Def_ECQit11
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

section

/- QIT.Util.Matrix -/
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

/-- Scalar multiplication as an explicit matrix-valued function. -/
def matrixScale {a : Type u} (c : Complex) (M : CMatrix a) : CMatrix a :=
  fun i j => c * M i j

variable {a : Type u} {b : Type v}

/-- `Tr_B` commutes with scalar multiplication. -/
theorem partialTraceB_smul [Fintype b] (c : ℂ) (X : CMatrix (Prod a b)) :
    partialTraceB (c • X) = c • partialTraceB X := by
  ext i i'
  simp only [partialTraceB, Matrix.smul_apply, smul_eq_mul]
  exact (Finset.mul_sum _ _ _).symm

/-- Taking `Tr_A` of a Kronecker product leaves the second factor scaled by
the trace of the first factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceA_kronecker [Fintype a] (M : CMatrix a) (N : CMatrix b) :
    partialTraceA (a := a) (b := b) (Matrix.kronecker M N) = matrixScale M.trace N := by
  ext j j'
  simp [partialTraceA, matrixScale, Matrix.trace, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- Taking `Tr_B` of a Kronecker product leaves the first factor scaled by the
trace of the second factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceB_kronecker [Fintype b] (M : CMatrix a) (N : CMatrix b) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker M N) = matrixScale N.trace M := by
  ext i i'
  change (Finset.univ.sum fun j : b => M i i' * N j j) =
    (Finset.univ.sum fun j : b => N j j) * M i i'
  calc
    (Finset.univ.sum fun j : b => M i i' * N j j) =
        M i i' * (Finset.univ.sum fun j : b => N j j) := by
      simpa using (Finset.mul_sum Finset.univ (fun j : b => N j j) (M i i')).symm
    _ = (Finset.univ.sum fun j : b => N j j) * M i i' := by
      rw [mul_comm]

end

end QIT

end

section

/- QIT.Core.State -/
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- `Tr_A (rho_A tensor sigma_B) = sigma_B`. -/
theorem partialTraceA_prod (rho : State a) (sigma : State b) :
    partialTraceA (a := a) (b := b) (rho.prod sigma).matrix = sigma.matrix := by
  rw [prod, partialTraceA_kronecker, rho.trace_eq_one]
  ext j j'
  simp [matrixScale]

variable [Fintype c] [DecidableEq c]

end State

end

end QIT

end

section

/- QIT.States.TraceNorm.Distance -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- For a positive semidefinite matrix, the trace norm is the real trace. -/
theorem traceNorm_posSemidef_eq_trace_re
    (A : CMatrix a) (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm]
  have hherm : Matrix.conjTranspose A = A := hA.isHermitian.eq
  have hsqrt : psdSqrt (Matrix.conjTranspose A * A) = A := by
    rw [hherm]
    simpa [psdSqrt, sq] using (CFC.sqrt_sq A hA.nonneg)
  rw [hsqrt]

namespace State

end State

end

end QIT

end

section

/- QIT.Classical.CQState -/
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble

end Ensemble

namespace Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- Block-diagonal reconstruction commutes with blockwise subtraction. -/
theorem blockDiagonal_sub (blocks blocks' : ι → CMatrix a) :
    blockDiagonal (fun x => blocks x - blocks' x) =
      blockDiagonal blocks - blockDiagonal blocks' := by
  classical
  unfold blockDiagonal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ext xi xj
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring

variable [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
/-- A block-diagonal classical-quantum matrix is positive semidefinite when
all diagonal blocks are positive semidefinite. -/
theorem blockDiagonal_posSemidef (blocks : ι → CMatrix a)
    (hblocks : ∀ x, (blocks x).PosSemidef) :
    (blockDiagonal blocks).PosSemidef := by
  classical
  unfold blockDiagonal
  exact Matrix.posSemidef_sum Finset.univ fun x _ =>
    (posSemidef_single x).kronecker (hblocks x)

omit [DecidableEq a] in
/-- The trace of a block-diagonal classical-quantum matrix is the sum of the
traces of its diagonal blocks. -/
@[simp]
theorem blockDiagonal_trace (blocks : ι → CMatrix a) :
    (blockDiagonal blocks).trace = ∑ x, (blocks x).trace := by
  classical
  unfold blockDiagonal
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hkr :
      ((Matrix.kronecker (Matrix.single x x (1 : ℂ)) (blocks x)).trace) =
        (Matrix.single x x (1 : ℂ)).trace * (blocks x).trace :=
    Matrix.trace_kronecker _ _
  rw [hkr, trace_single_one, if_pos rfl]
  simp

omit [DecidableEq a] in
/-- Block-diagonal reconstruction commutes with blockwise multiplication. -/
theorem blockDiagonal_mul (blocks₁ blocks₂ : ι → CMatrix a) :
    blockDiagonal blocks₁ * blockDiagonal blocks₂ =
      blockDiagonal (fun x => blocks₁ x * blocks₂ x) := by
  classical
  ext xi xj
  rcases xi with ⟨x, i⟩
  rcases xj with ⟨y, j⟩
  by_cases hxy : x = y
  · subst y
    calc
      (blockDiagonal blocks₁ * blockDiagonal blocks₂) (x, i) (x, j) =
          ∑ z : ι, ∑ k : a,
            blockDiagonal blocks₁ (x, i) (z, k) *
              blockDiagonal blocks₂ (z, k) (x, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ =
          ∑ k : a,
            blockDiagonal blocks₁ (x, i) (x, k) *
              blockDiagonal blocks₂ (x, k) (x, j) := by
            rw [Finset.sum_eq_single x]
            · intro z _ hz
              apply Finset.sum_eq_zero
              intro k _
              have hxz : x ≠ z := fun h => hz h.symm
              have hleft :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₁ hxz) i) k
              simp [block] at hleft
              simp [hleft]
            · simp
      _ = ∑ k : a, blocks₁ x i k * blocks₂ x k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hleft :=
              congrFun (congrFun (blockDiagonal_block_self blocks₁ x) i) k
            have hright :=
              congrFun (congrFun (blockDiagonal_block_self blocks₂ x) k) j
            simpa [block] using congrArg₂ (fun u v => u * v) hleft hright
      _ = (blocks₁ x * blocks₂ x) i j := by
            rw [Matrix.mul_apply]
      _ = blockDiagonal (fun x => blocks₁ x * blocks₂ x) (x, i) (x, j) := by
            have hblock :=
              congrFun (congrFun
                (blockDiagonal_block_self (fun x => blocks₁ x * blocks₂ x) x) i) j
            simpa [block] using hblock.symm
  · calc
      (blockDiagonal blocks₁ * blockDiagonal blocks₂) (x, i) (y, j) =
          ∑ z : ι, ∑ k : a,
            blockDiagonal blocks₁ (x, i) (z, k) *
              blockDiagonal blocks₂ (z, k) (y, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro z _
            by_cases hzx : z = x
            · subst z
              apply Finset.sum_eq_zero
              intro k _
              have hright :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₂ hxy) k) j
              simp [block] at hright
              simp [hright]
            · apply Finset.sum_eq_zero
              intro k _
              have hxz : x ≠ z := fun h => hzx h.symm
              have hleft :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₁ hxz) i) k
              simp [block] at hleft
              simp [hleft]
      _ = blockDiagonal (fun x => blocks₁ x * blocks₂ x) (x, i) (y, j) := by
            have hblock :=
              congrFun (congrFun
                (blockDiagonal_block_ne (fun x => blocks₁ x * blocks₂ x) hxy) i) j
            simpa [block] using hblock.symm

end Classical

end

end QIT

end

section

/- QIT.Core.Measurement -/
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

variable {x : Type u} {a : Type v}
variable [Fintype x] [Fintype a] [DecidableEq a]

/-- A finite discrete POVM with outcomes indexed by `x`. -/
structure POVM (x : Type u) (a : Type v) [Fintype x] [Fintype a] [DecidableEq a] where
  /-- The POVM effect for outcome `x`. -/
  effects : x → CMatrix a
  /-- Each effect is positive semidefinite. -/
  pos : ∀ y, (effects y).PosSemidef
  /-- The effects sum to the identity. -/
  sum_eq_one : ∑ y, effects y = 1

namespace POVM

variable (M : POVM x a)

/-- The POVM effects sum to the identity matrix. -/
@[simp]
theorem sum_effects : ∑ y, M.effects y = 1 := M.sum_eq_one

/-- The binary POVM associated to a single effect `0 <= E <= 1`.

The `true` outcome is the effect `E`, while `false` is its complement. -/
def binaryOfEffect (E : CMatrix a) (hEpos : E.PosSemidef) (hEle : E ≤ 1) :
    POVM Bool a where
  effects accept := if accept then E else 1 - E
  pos accept := by
    by_cases h : accept
    · simp [h, hEpos]
    · have hcomp : (1 - E).PosSemidef := by
        simpa [Matrix.le_iff] using hEle
      simp [h, hcomp]
  sum_eq_one := by
    rw [Fintype.sum_bool]
    simp

variable {b : Type w} [Fintype b] [DecidableEq b]

end POVM

end

end QIT

end

section

/- QIT.Core.Channel -/
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace Channel

variable {c : Type w}
variable [Fintype c] [DecidableEq c]

def prepareMap {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) : MatrixMap x b where
  toFun X := ∑ x, X x x • (rho x).matrix
  map_add' X Y := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' r X := by
    simp [Finset.smul_sum, smul_smul]

theorem prepareMap_single {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) (i i' : x) :
    prepareMap rho (Matrix.single i i' (1 : Complex)) =
      if i = i' then (rho i).matrix else (0 : CMatrix b) := by
  ext r s
  by_cases h : i = i'
  · subst h
    rw [if_pos rfl]
    change (∑ x, Matrix.single i i (1 : Complex) x x • (rho x).matrix) r s = (rho i).matrix r s
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro x _ hx
      have hxi : i ≠ x := by
        intro hxi
        exact hx hxi.symm
      simp [Matrix.single, hxi]
    · intro hi
      simp at hi
  · rw [if_neg h]
    change (∑ x, Matrix.single i i' (1 : Complex) x x • (rho x).matrix) r s = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : i = x
    · have hx' : i' ≠ x := by
        intro hx'
        exact h (hx.trans hx'.symm)
      simp [Matrix.single, hx, hx']
    · simp [Matrix.single, hx]

theorem prepareMap_choi {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) :
    MatrixMap.choi (prepareMap rho) =
      ∑ x, Matrix.kronecker (Matrix.single x x (1 : Complex)) (rho x).matrix := by
  ext xb xb'
  rcases xb with ⟨x, b1⟩
  rcases xb' with ⟨x', b2⟩
  by_cases h : x = x'
  · subst h
    rw [MatrixMap.choi, prepareMap_single rho x x, if_pos rfl]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single x]
    · simp [Matrix.kronecker, Matrix.single]
    · intro z _ hz
      simp [Matrix.kronecker, Matrix.single, hz]
    · intro hx
      simp at hx
  · rw [MatrixMap.choi, prepareMap_single rho x x', if_neg h]
    simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.single]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    have hneq : ¬ (z = x ∧ z = x') := by
      intro hz
      exact h (hz.1.symm.trans hz.2)
    simp [hneq]

theorem prepareMap_isCompletelyPositive {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) :
    MatrixMap.IsCompletelyPositive (prepareMap rho) := by
  rw [MatrixMap.IsCompletelyPositive, prepareMap_choi rho]
  exact Matrix.posSemidef_sum Finset.univ fun x _ =>
    (posSemidef_single x).kronecker (rho x).pos

theorem prepareMap_isTracePreserving {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) :
    MatrixMap.IsTracePreserving (prepareMap rho) := by
  intro X
  change (∑ x, X x x • (rho x).matrix).trace = X.trace
  calc
    (∑ x, X x x • (rho x).matrix).trace = ∑ x, X x x := by
      simp only [Matrix.trace_sum, Matrix.trace_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa using congrArg (fun z => X x x • z) (rho x).trace_eq_one
    _ = X.trace := by
      rw [Matrix.trace]
      simp [Matrix.diag]

def measureMap {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) : MatrixMap a y where
  toFun X := ∑ y, (X * M.effects y).trace • Matrix.single y y (1 : Complex)
  map_add' X Y := by
    simp [Matrix.add_mul, Finset.sum_add_distrib, add_smul]
  map_smul' r X := by
    simp [Matrix.trace_smul, Finset.smul_sum]

theorem measureMap_choi {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) :
    MatrixMap.choi (measureMap M) =
      ∑ y, Matrix.kronecker (Matrix.transpose (M.effects y)) (Matrix.single y y (1 : Complex)) := by
  ext ay ay'
  rcases ay with ⟨a1, y1⟩
  rcases ay' with ⟨a2, y2⟩
  change
    ((∑ x, (Matrix.single a1 a2 (1 : Complex) * M.effects x).trace • Matrix.single x x (1 : Complex))
      y1 y2) =
      (∑ x, Matrix.kronecker (Matrix.transpose (M.effects x)) (Matrix.single x x (1 : Complex)))
        (a1, y1) (a2, y2)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker]
  change
    (∑ x,
      (Matrix.single a1 a2 (1 : Complex) * M.effects x).trace *
        Matrix.single x x (1 : Complex) y1 y2) =
      ∑ x, (M.effects x) a2 a1 * Matrix.single x x (1 : Complex) y1 y2
  refine Finset.sum_congr rfl fun x _ => ?_
  have htrace :
      ((Matrix.single a1 a2 (1 : Complex)) * M.effects x).trace = (M.effects x) a2 a1 := by
    simpa using (Matrix.trace_single_mul a1 a2 (1 : Complex) (M.effects x))
  rw [htrace]

theorem measureMap_isCompletelyPositive {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) :
    MatrixMap.IsCompletelyPositive (measureMap M) := by
  rw [MatrixMap.IsCompletelyPositive, measureMap_choi M]
  exact Matrix.posSemidef_sum Finset.univ fun y _ =>
    (M.pos y).transpose.kronecker (posSemidef_single y)

theorem measureMap_isTracePreserving {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) :
    MatrixMap.IsTracePreserving (measureMap M) := by
  intro X
  change (∑ y, (X * M.effects y).trace • Matrix.single y y (1 : Complex)).trace = X.trace
  calc
    (∑ y, (X * M.effects y).trace • Matrix.single y y (1 : Complex)).trace =
        ∑ y, (X * M.effects y).trace := by
      simp only [Matrix.trace_sum, Matrix.trace_smul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    _ = (∑ y, X * M.effects y).trace := by
      rw [Matrix.trace_sum]
    _ = (X * ∑ y, M.effects y).trace := by
      congr 1
      simpa using (Matrix.mul_sum Finset.univ M.effects X).symm
    _ = (X * 1).trace := by rw [M.sum_eq_one]
    _ = X.trace := by simp

/-- A classical-quantum preparation channel from a finite register into states. -/
def prepare {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) : Channel x b where
  map := prepareMap rho
  completelyPositive := prepareMap_isCompletelyPositive rho
  tracePreserving := prepareMap_isTracePreserving rho
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (prepareMap rho)
      (prepareMap_isCompletelyPositive rho)

/-- A quantum-classical measurement channel associated to a discrete POVM. -/
def measure {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) : Channel a y where
  map := measureMap M
  completelyPositive := measureMap_isCompletelyPositive M
  tracePreserving := measureMap_isTracePreserving M
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (measureMap M)
      (measureMap_isCompletelyPositive M)

/-- The measurement channel returns the Born-rule diagonal classical state. -/
@[simp]
theorem measure_map {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) (X : CMatrix a) :
    (measure M).map X = ∑ y, (X * M.effects y).trace • Matrix.single y y (1 : Complex) := by
  show measureMap M X = _
  rfl

/-- The measurement channel applied to a state yields a diagonal classical state. -/
theorem measure_map_state_diagonal {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) (rho : State a) :
    (measure M).map rho.matrix =
      Matrix.diagonal (fun y => (rho.matrix * M.effects y).trace) := by
  rw [measure_map]
  simpa using (Matrix.sum_single_eq_diagonal fun y => (rho.matrix * M.effects y).trace)

variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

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

section

/- QIT.Classical.Bridge -/
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT
namespace Classical

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- The pure classical basis state supported on one label. -/
def basisState (x : ι) : State ι where
  matrix := Matrix.single x x (1 : ℂ)
  pos := posSemidef_single x
  trace_eq_one := by
    rw [trace_single_one, if_pos rfl]

@[simp]
theorem basisState_prod_matrix_apply
    {a : Type v} [Fintype a] [DecidableEq a]
    (x y y' : ι) (σ : State a) (i j : a) :
    ((basisState x).prod σ).matrix (y, i) (y', j) =
      Matrix.single x x (1 : ℂ) y y' * σ.matrix i j := by
  rfl

variable [Fintype a] [DecidableEq a]

variable {y : Type u}
variable [Fintype y] [DecidableEq y]

end

end Classical
end QIT

end

section

/- QIT.States.Schatten -/
open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace Matrix

omit [DecidableEq a] in
/-- A PSD summand is supported by the PSD sum. -/
theorem Supports.left_of_posSemidef_add {M N : CMatrix a}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    Supports M (M + N) := by
  intro v hv
  let qM : ℂ := dotProduct (star v) (Matrix.mulVec M v)
  let qN : ℂ := dotProduct (star v) (Matrix.mulVec N v)
  let f : Bool → ℂ := fun b => cond b qM qN
  have hsum_zero : ∑ b : Bool, f b = 0 := by
    have h := congrArg (fun w => dotProduct (star v) w) hv
    simp [f, qM, qN, Matrix.add_mulVec, dotProduct_add] at h ⊢
    exact h
  have hnonneg : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ f b := by
    intro b _hb
    cases b <;> simp [f, qM, qN, hM.dotProduct_mulVec_nonneg,
      hN.dotProduct_mulVec_nonneg]
  have hqM_zero : qM = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero true
      (Finset.mem_univ true)
  exact (hM.dotProduct_mulVec_zero_iff v).mp
    (show dotProduct (star v) (Matrix.mulVec M v) = 0 from hqM_zero)

variable {r : Type v} [Fintype r] [DecidableEq r]

end Matrix

namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]

end State

section RpowContinuity

open scoped Matrix.Norms.L2Operator

end RpowContinuity

/-- PSD power traces are bounded by the sum of diagonal `p`-powers in the
concave range `0 ≤ p ≤ 1`. -/
theorem psdTracePower_le_posSemidef_sum_diagonal_re_rpow
    {B : CMatrix a} (hB : B.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psdTracePower B hB p ≤ ∑ i, (B i i).re ^ p := by
  classical
  have hpoint :
      ∀ i, (∑ j,
        Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
          hB.isHermitian.eigenvalues j ^ p) ≤ (B i i).re ^ p :=
    fun i => eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow hB hp0 hp1 i
  have hdouble :
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ p) =
        ∑ j, hB.isHermitian.eigenvalues j ^ p := by
    calc
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ p)
          = ∑ j, ∑ i,
              Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
                hB.isHermitian.eigenvalues j ^ p := by
              rw [Finset.sum_comm]
      _ = ∑ j,
              (∑ i, Complex.normSq
                ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)) *
                hB.isHermitian.eigenvalues j ^ p := by
              simp [Finset.sum_mul]
      _ = ∑ j, hB.isHermitian.eigenvalues j ^ p := by
              simp_rw [unitary_col_normSq_sum hB.isHermitian.eigenvectorUnitary]
              simp
  rw [psdTracePower_eq_sum_eigenvalues_rpow]
  rw [← hdouble]
  exact Finset.sum_le_sum fun i _ => hpoint i

/-- PSD power traces multiply over Kronecker products. -/
theorem psdTracePower_kronecker
    {b : Type v} [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : Real} (hp : 0 <= p) :
    psdTracePower (Matrix.kronecker A B) (hA.kronecker hB) p =
      psdTracePower A hA p * psdTracePower B hB p := by
  -- (the RHS); target the Kronecker occurrence explicitly with the named
  -- rfl lemma instead of the definition name.
  rw [psdTracePower_eq (Matrix.kronecker A B) (hA.kronecker hB) p,
    cMatrix_rpow_kronecker_nonneg hA hB hp]
  change (Matrix.kroneckerMap (fun x y => x * y) (CFC.rpow A p)
      (CFC.rpow B p)).trace.re =
    psdTracePower A hA p * psdTracePower B hB p
  rw [Matrix.trace_kronecker]
  have hAim : ((CFC.rpow A p).trace).im = 0 := by
    have htrace_nonneg : 0 <= (CFC.rpow A p).trace :=
      Matrix.PosSemidef.trace_nonneg
        (cMatrix_rpow_posSemidef (A := A) (s := p) hA)
    exact htrace_nonneg.2.symm
  have hBim : ((CFC.rpow B p).trace).im = 0 := by
    have htrace_nonneg : 0 <= (CFC.rpow B p).trace :=
      Matrix.PosSemidef.trace_nonneg
        (cMatrix_rpow_posSemidef (A := B) (s := p) hB)
    exact htrace_nonneg.2.symm
  rw [Complex.mul_re, hAim, hBim]
  simp [psdTracePower]

namespace SchattenOrder

end SchattenOrder

end

end QIT

end

section

/- QIT.States.TraceNorm.Variational -/
open scoped ComplexOrder MatrixOrder

open Matrix


namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State

end State

namespace ReferenceIsometry

universe w

variable {b : Type v} [Fintype b] [DecidableEq b]

end ReferenceIsometry

end

end QIT

end

section

/- QIT.Information.Entropy.Entropy -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

section Log2OrderTransport

open Set

end Log2OrderTransport

namespace State

/-- Eigenvalues of a state sum to one. -/
private lemma eigenvalue_sum (ρ : State a) :
    ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 := by
  have hc : (∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 := by
    exact ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using hc)

/-- Eigenvalues of a state are bounded above by one. -/
private lemma eigenvalue_le_one (ρ : State a) (i : a) :
    ρ.pos.isHermitian.eigenvalues i ≤ 1 := by
  have hnonneg (j : a) : 0 ≤ ρ.pos.isHermitian.eigenvalues j :=
    ρ.pos.eigenvalues_nonneg j
  have hsum : ∑ j, ρ.pos.isHermitian.eigenvalues j = 1 :=
    eigenvalue_sum ρ
  calc ρ.pos.isHermitian.eigenvalues i
      ≤ ρ.pos.isHermitian.eigenvalues i
        + ∑ j ∈ Finset.univ.erase i, ρ.pos.isHermitian.eigenvalues j :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hnonneg j))
    _ = ∑ j, ρ.pos.isHermitian.eigenvalues j := by
          rw [add_comm]
          exact Finset.sum_erase_add (s := Finset.univ)
            (f := fun j => ρ.pos.isHermitian.eigenvalues j) (Finset.mem_univ i)
    _ = 1 := hsum

/-- Von Neumann entropy is nonnegative: S(rho) >= 0. -/
theorem vonNeumann_nonneg (ρ : State a) : 0 ≤ vonNeumann ρ := by
  let hH : ρ.matrix.IsHermitian := ρ.pos.isHermitian
  have hnonneg (i : a) : 0 ≤ hH.eigenvalues i := ρ.pos.eigenvalues_nonneg i
  have hle1 (i : a) : hH.eigenvalues i ≤ 1 := eigenvalue_le_one ρ i
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro i _
  by_cases hl : hH.eigenvalues i = 0
  · simp only [xlog2, if_pos hl]
    exact le_rfl
  · simp only [xlog2, if_neg hl]
    have hpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hnonneg i) (Ne.symm hl)
    have hlog2le : log2 (hH.eigenvalues i) ≤ 0 := by
      unfold log2
      exact div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (hnonneg i) (hle1 i)) (le_of_lt (Real.log_pos one_lt_two))
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hlog2le

/-- For x >= 0, x * Real.log x >= x - 1. -/
private lemma xlog_self_ge_sub_one {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log x ≥ x - 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · have hl := Real.one_sub_inv_le_log_of_pos h
    nlinarith [hl, mul_inv_cancel₀ (ne_of_gt h)]
  · rw [← h]
    norm_num

/-- Von Neumann entropy is bounded by log2(dim).

S(rho) <= log2(Fintype.card a).
-/
theorem vonNeumann_le_log_card (ρ : State a) :
    vonNeumann ρ ≤ log2 (Fintype.card a) := by
  let hH : ρ.matrix.IsHermitian := ρ.pos.isHermitian
  have hnonneg (i : a) : 0 ≤ hH.eigenvalues i := ρ.pos.eigenvalues_nonneg i
  have hsum : ∑ i, hH.eigenvalues i = 1 := eigenvalue_sum ρ
  have hcard_pos : 0 < Fintype.card a := by
    by_contra hcard
    have hcard_zero : Fintype.card a = 0 := Nat.eq_zero_of_not_pos hcard
    have : IsEmpty a := Fintype.card_eq_zero_iff.mp hcard_zero
    have hsum_zero : ∑ i, hH.eigenvalues i = 0 := by simp
    have : (0 : ℝ) = 1 := hsum_zero.symm.trans hsum
    norm_num at this
  have hnreal : (0 : ℝ) < Fintype.card a := Nat.cast_pos.mpr hcard_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Key identity: xlog2(x) * Real.log 2 = x * Real.log x for x >= 0
  have hxlog2_mul (x : ℝ) (hx : 0 ≤ x) : xlog2 x * Real.log 2 = x * Real.log x := by
    by_cases h : x = 0
    · simp [xlog2, h]
    · simp only [xlog2, if_neg h, log2]
      field_simp [ne_of_gt hlog2_pos]
  -- Suffices: vonNeumann ρ * Real.log 2 ≤ Real.log n
  -- Because: vonNeumann ≤ log2 n = Real.log n / Real.log 2
  --   iff (le_div_iff₀ hlog2_pos): vonNeumann * Real.log 2 ≤ Real.log n
  rw [show log2 (Fintype.card a) = Real.log (Fintype.card a) / Real.log 2 from rfl]
  rw [le_div_iff₀ hlog2_pos]
  -- Goal: vonNeumann ρ * Real.log 2 ≤ Real.log (Fintype.card a)
  -- vonNeumann = -(∑ xlog2(λᵢ))
  -- So vonNeumann * Real.log 2 = -(∑ xlog2(λᵢ)) * Real.log 2 = -(∑ xlog2(λᵢ) * Real.log 2)
  have hvn_mul : vonNeumann ρ * Real.log 2 =
      -∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
    rw [vonNeumann]
    calc
      (-(∑ i, xlog2 (hH.eigenvalues i))) * Real.log 2
          = -((∑ i, xlog2 (hH.eigenvalues i)) * Real.log 2) := by ring
      _ = -(∑ i, xlog2 (hH.eigenvalues i) * Real.log 2) := by
        rw [Finset.sum_mul]
      _ = -∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact hxlog2_mul _ (hnonneg i)
  rw [hvn_mul]
  -- Now: -(∑ λᵢ ln λᵢ) ≤ Real.log n
  -- KL divergence: ∑ λᵢ * ln(λᵢ * n) ≥ 0, which expands to ∑ λᵢ ln λᵢ ≥ -ln n
  -- So -(∑ λᵢ ln λᵢ) ≤ ln n
  -- Prove KL ≥ 0 via: λᵢ * ln(λᵢ * n) ≥ λᵢ - 1/n for each i
  have hKL : 0 ≤ ∑ i, hH.eigenvalues i
      * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) := by
    have hbound : ∀ i, hH.eigenvalues i
        * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
        ≥ hH.eigenvalues i - 1 / ↑(Fintype.card a) := by
      intro i
      by_cases hl : hH.eigenvalues i = 0
      · simp [hl, Real.log_zero]
      · have hlpos : 0 < hH.eigenvalues i := lt_of_le_of_ne (hnonneg i) (Ne.symm hl)
        have hprod : 0 < hH.eigenvalues i * ↑(Fintype.card a) :=
          mul_pos hlpos hnreal
        have hxi := xlog_self_ge_sub_one (le_of_lt hprod)
        have : hH.eigenvalues i * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
            ≥ hH.eigenvalues i - 1 / ↑(Fintype.card a) := by
          have hdiv :
              (hH.eigenvalues i * ↑(Fintype.card a) - 1) / ↑(Fintype.card a)
                ≤ (hH.eigenvalues i * ↑(Fintype.card a)
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)))
                    / ↑(Fintype.card a) :=
            div_le_div_of_nonneg_right hxi (le_of_lt hnreal)
          calc
            hH.eigenvalues i - 1 / ↑(Fintype.card a)
                = (hH.eigenvalues i * ↑(Fintype.card a) - 1)
                    / ↑(Fintype.card a) := by
                    field_simp [ne_of_gt hnreal]
            _ ≤ (hH.eigenvalues i * ↑(Fintype.card a)
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)))
                    / ↑(Fintype.card a) := hdiv
            _ = hH.eigenvalues i
                    * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) := by
                    field_simp [ne_of_gt hnreal]
        exact this
    calc (0 : ℝ)
        = ∑ i, (hH.eigenvalues i - 1 / ↑(Fintype.card a)) := by
          rw [Finset.sum_sub_distrib]
          rw [hsum, Finset.sum_const]
          simp
          field_simp [ne_of_gt hnreal]
          ring
      _ ≤ ∑ i, hH.eigenvalues i
          * Real.log (hH.eigenvalues i * ↑(Fintype.card a)) :=
        Finset.sum_le_sum (fun i _ => hbound i)
  have hexpand_KL : ∑ i, hH.eigenvalues i
      * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
    = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
      + Real.log ↑(Fintype.card a) := by
    calc
      ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i * ↑(Fintype.card a))
          = ∑ i, (hH.eigenvalues i * Real.log (hH.eigenvalues i)
              + hH.eigenvalues i * Real.log ↑(Fintype.card a)) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hl : hH.eigenvalues i = 0
            · simp [hl, Real.log_zero]
            · have hlpos : 0 < hH.eigenvalues i :=
                lt_of_le_of_ne (hnonneg i) (Ne.symm hl)
              rw [Real.log_mul (ne_of_gt hlpos) (ne_of_gt hnreal)]
              ring
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + ∑ i, hH.eigenvalues i * Real.log ↑(Fintype.card a) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + (∑ i, hH.eigenvalues i) * Real.log ↑(Fintype.card a) := by
            rw [Finset.sum_mul]
      _ = ∑ i, hH.eigenvalues i * Real.log (hH.eigenvalues i)
          + Real.log ↑(Fintype.card a) := by
            rw [hsum]
            ring
  -- From KL: sum λᵢ ln λᵢ ≥ -ln n
  linarith [hKL, hexpand_KL]

variable {b : Type v} [Fintype b] [DecidableEq b]

variable {c : Type w} [Fintype c] [DecidableEq c]

/-- The von Neumann entropy of a one-dimensional (`PUnit`) state is zero. -/
theorem vonNeumann_punit_eq_zero (ρ : State PUnit.{u + 1}) :
    ρ.vonNeumann = 0 := by
  exact le_antisymm (by simpa [log2] using vonNeumann_le_log_card ρ) (vonNeumann_nonneg ρ)

end State

namespace State

/-- The quantum mutual information of a `PUnit × PUnit` state is zero. -/
theorem mutualInformation_punit_punit_eq_zero
    (ρ : State (Prod PUnit.{u + 1} PUnit.{v + 1})) :
    QIT.mutualInformation ρ = 0 := by
  have hA : ρ.marginalA.vonNeumann = 0 := vonNeumann_punit_eq_zero ρ.marginalA
  have hB : ρ.marginalB.vonNeumann = 0 := vonNeumann_punit_eq_zero ρ.marginalB
  have hAB : ρ.vonNeumann = 0 := by
    exact le_antisymm (by simpa [log2] using vonNeumann_le_log_card ρ) (vonNeumann_nonneg ρ)
  simp [QIT.mutualInformation, hA, hB, hAB]

end State

end

end QIT

end

section

/- QIT.Information.Entropy.EntropyTensorPower -/
open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- The Kronecker product of two Hermitian matrices is Hermitian. -/
theorem kronecker_isHermitian (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.kronecker A B).IsHermitian := by
  show (Matrix.kronecker A B)ᴴ = Matrix.kronecker A B
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker,
    show Aᴴ = A from hA.eq, show Bᴴ = B from hB.eq]

/-- Eigenvalues of a Kronecker product are pairwise products of eigenvalues.

For Hermitian `A` (eigenvalues `αᵢ`) and `B` (eigenvalues `βⱼ`), the eigenvalue
multiset of `A ⊗ B` is `{αᵢ βⱼ : i ∈ a, j ∈ b}`. -/
theorem eigenvalueMultiset_kronecker (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    eigenvalueMultiset (kronecker_isHermitian A B hA hB) =
      (eigenvalueMultiset hA).bind fun α =>
        (eigenvalueMultiset hB).map fun β => α * β := by
  -- Diagonalize both factors spectrally.
  let UA : Matrix.unitaryGroup a ℂ := hA.eigenvectorUnitary
  let UB : Matrix.unitaryGroup b ℂ := hB.eigenvectorUnitary
  let U : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      Matrix.kronecker_mem_unitary UA.2 UB.2⟩
  let α : a → ℝ := hA.eigenvalues
  let β : b → ℝ := hB.eigenvalues
  let dprod : Prod a b → ℝ := fun i => α i.1 * β i.2
  have hA_spec : A = Unitary.conjStarAlgAut ℂ _ UA
      (Matrix.diagonal fun i => (α i : ℂ)) := by
    simpa [UA, α, Function.comp_def] using hA.spectral_theorem
  have hB_spec : B = Unitary.conjStarAlgAut ℂ _ UB
      (Matrix.diagonal fun i => (β i : ℂ)) := by
    simpa [UB, β, Function.comp_def] using hB.spectral_theorem
  -- `A ⊗ B = (Uₐ ⊗ U_B) · diag(α·β) · (Uₐ ⊗ U_B)†`.
  have hAB_spec : Matrix.kronecker A B = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal fun i => (dprod i : ℂ)) := by
    rw [hA_spec, hB_spec]
    simp only [Unitary.conjStarAlgAut_apply, dprod, star_eq_conjTranspose,
      U, Matrix.kronecker, ← Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
      Complex.ofReal_mul]
  have hDprod_self : IsSelfAdjoint fun i : Prod a b => (dprod i : ℂ) := by
    show star ((fun i : Prod a b => (dprod i : ℂ))) = (fun i => (dprod i : ℂ))
    funext i
    show (starRingEnd ℂ) ((dprod i : ℝ) : ℂ) = ((dprod i : ℝ) : ℂ)
    exact Complex.conj_ofReal _
  have hDiagDprod : (Matrix.diagonal fun i => (dprod i : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ hDprod_self
  -- Characteristic polynomials agree by similarity invariance.
  have hCharpoly :
      (Matrix.kronecker A B).charpoly =
        (Matrix.diagonal fun i => (dprod i : ℂ)).charpoly := by
    rw [hAB_spec, charpoly_conjStarAlgAut]
  -- Equal characteristic polynomials give equal eigenvalue functions.
  have hEigEq :
      (kronecker_isHermitian A B hA hB).eigenvalues =
        hDiagDprod.eigenvalues :=
    (kronecker_isHermitian A B hA hB).eigenvalues_eq_eigenvalues_iff hDiagDprod
      |>.mpr hCharpoly
  -- Reduce to the diagonal spectrum and unfold the bind form.
  show Multiset.map (kronecker_isHermitian A B hA hB).eigenvalues
        Finset.univ.val = _
  rw [hEigEq]
  -- Fold LHS into the `eigenvalueMultiset` form so the diagonal lemma applies.
  show eigenvalueMultiset hDiagDprod =
      (eigenvalueMultiset hA).bind fun α_ =>
        (eigenvalueMultiset hB).map fun β_ => α_ * β_
  rw [eigenvalueMultiset_diagonal_ofReal dprod hDiagDprod]
  -- Convert `map dprod univ_{a×b}` to the bind over the factor multisets.
  show Multiset.map dprod (Finset.univ : Finset (Prod a b)).val =
      (Multiset.map hA.eigenvalues (Finset.univ : Finset a).val).bind
        fun α_ => (Multiset.map hB.eigenvalues (Finset.univ : Finset b).val).map
          fun β_ => α_ * β_
  rw [← Finset.univ_product_univ, Finset.product_val]
  -- Unfold `s ×ˢ t = s.bind fun a => t.map (Prod.mk a)` (definition of
  -- `Multiset.product`) and push the maps through the binds until both sides
  -- are binds over the factor index multisets.
  show Multiset.map (fun p => α p.1 * β p.2)
        ((Finset.univ : Finset a).val.bind
          fun x => (Finset.univ : Finset b).val.map fun y => (x, y)) = _
  simp only [Multiset.map_bind, Multiset.map_map, Function.comp_def,
    Multiset.bind_map]
  -- Both sides now reduce to `univ_a.val.bind (fun a => map (α a * β ·) univ_b.val)`,
  -- since `α = hA.eigenvalues` and `β = hB.eigenvalues` by definition.
  rfl

namespace State

end State

namespace State

/-- `xlog2 x * Real.log 2 = x * Real.log x` for `0 ≤ x`. -/
private lemma xlog2_mul_log2_self {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp

/-- For nonneg `x, y`, the entropy-split identity (each side times
`Real.log 2`):
`xlog2 (x * y) · log 2 = y · (xlog2 x · log 2) + x · (xlog2 y · log 2)`. -/
private lemma xlog2_mul_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xlog2 (x * y) * Real.log 2 =
      y * (xlog2 x * Real.log 2) + x * (xlog2 y * Real.log 2) := by
  rw [xlog2_mul_log2_self (mul_nonneg hx hy), xlog2_mul_log2_self hx,
      xlog2_mul_log2_self hy]
  by_cases hzx : x = 0 <;> by_cases hzy : y = 0
  · simp [hzx, hzy, Real.log_zero]
  · simp only [hzx, zero_mul, Real.log_zero, mul_zero]; ring
  · simp only [hzy, mul_zero, Real.log_zero, mul_zero]; ring
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hzy)
    rw [Real.log_mul (ne_of_gt hxp) (ne_of_gt hyp)]
    ring

/-- Inner sum: `∑_{y ∈ t} xlog2 (x * y) · log 2 =
x · (∑_t xlog2 · log 2) + (∑_t y) · (xlog2 x · log 2)`. -/
private lemma xlog2_sum_inner (t : Multiset ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (t.map (fun y => xlog2 (x * y))).sum * Real.log 2 =
      x * ((t.map xlog2).sum * Real.log 2) +
        t.sum * (xlog2 x * Real.log 2) := by
  -- (1) Pull the `· Real.log 2` inside the sum.
  rw [← multiset_sum_mul_const]
  -- (2) Per-element congruence via the product-split identity.
  rw [Multiset.map_congr rfl (fun y hy => xlog2_mul_split hx (ht y hy))]
  -- (3) Distribute over `+`, then factor each summand by a constant.
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_y y * (xlog2 x * log 2) = (Σ_y y) * (xlog2 x * log 2)
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder x * (xlog2 y * log 2) into xlog2 y * (x * log 2),
    -- then factor out (x * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun y _ =>
        (by ring : x * (xlog2 y * Real.log 2) = xlog2 y * (x * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- Sum of `xlog2 (x * y)` over a Kronecker-pair multiset equals
`(sum t) · (∑_s xlog2 · log 2) + (sum s) · (∑_t xlog2 · log 2)`,
i.e. each side scaled by `Real.log 2`. This is the single-step recursion
driving entropy additivity; it is the only place `Real.log_mul` enters. -/
private lemma xlog2_sum_kroneckerBind_mul_log2 (s t : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (Multiset.map xlog2 (s.bind fun x => t.map fun y => x * y)).sum * Real.log 2 =
      t.sum * ((s.map xlog2).sum * Real.log 2) +
        s.sum * ((t.map xlog2).sum * Real.log 2) := by
  -- Expand the outer map over the bind, then sum the inner maps via
  -- `multiset_sum_bind`, then pull `· Real.log 2` inside the outer sum so the
  -- per-element `xlog2_sum_inner` identity applies directly.
  rw [Multiset.map_bind, multiset_sum_bind, ← multiset_sum_mul_const]
  rw [Multiset.map_congr rfl (fun x hx =>
      Eq.trans
        (congrArg (fun m => m.sum * Real.log 2)
          (Multiset.map_map xlog2 (fun y => x * y) t))
        (xlog2_sum_inner t x (hs x hx) ht))]
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_x x * ((t.map xlog2).sum * log 2) = (s.sum) * (...).
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder t.sum * (xlog2 x * log 2) into xlog2 x * (t.sum * log 2),
    -- then factor out (t.sum * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun x _ =>
        (by ring : t.sum * (xlog2 x * Real.log 2) = xlog2 x * (t.sum * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- Von Neumann entropy is additive on product states:
`S(ρ ⊗ σ) = S(ρ) + S(σ)`. -/
theorem vonNeumann_prod (ρ : State a) (σ : State b) :
    vonNeumann (ρ.prod σ) = vonNeumann ρ + vonNeumann σ := by
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
      vonNeumann_eq_neg_sum_eigenvalueMultiset,
      vonNeumann_eq_neg_sum_eigenvalueMultiset]
  have hspec :
      eigenvalueMultiset (ρ.prod σ).pos.isHermitian =
        (eigenvalueMultiset ρ.pos.isHermitian).bind fun x =>
          (eigenvalueMultiset σ.pos.isHermitian).map fun y => x * y := by
    simpa [State.prod] using
      eigenvalueMultiset_kronecker ρ.matrix σ.matrix
        ρ.pos.isHermitian σ.pos.isHermitian
  rw [hspec]
  let s : Multiset ℝ := eigenvalueMultiset ρ.pos.isHermitian
  let t : Multiset ℝ := eigenvalueMultiset σ.pos.isHermitian
  have hLog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hScale :
      (Multiset.map xlog2 (s.bind fun x => t.map fun y => x * y)).sum *
          Real.log 2 =
        ((s.map xlog2).sum + (t.map xlog2).sum) * Real.log 2 := by
    rw [xlog2_sum_kroneckerBind_mul_log2 s t
        (by simpa [s] using eigenvalueMultiset_nonneg ρ)
        (by simpa [t] using eigenvalueMultiset_nonneg σ)]
    rw [show t.sum = 1 by simpa [t] using eigenvalueMultiset_sum σ]
    rw [show s.sum = 1 by simpa [s] using eigenvalueMultiset_sum ρ]
    ring
  have hEq :
      (Multiset.map xlog2 (s.bind fun x => t.map fun y => x * y)).sum =
        (s.map xlog2).sum + (t.map xlog2).sum :=
    mul_right_cancel₀ hLog2 hScale
  change
    -((Multiset.map xlog2 (s.bind fun x => t.map fun y => x * y)).sum) =
      -(s.map xlog2).sum + -(t.map xlog2).sum
  rw [hEq]
  ring

end State

end

end QIT

end

section

/- QIT.Information.Entropy.RelativeEntropyTraceLog -/
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u

noncomputable section

namespace Matrix

end Matrix

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

@[simp]
theorem relativeEntropy_eq_coe_of_supports
    (rho sigma : State a) (hSupport : Matrix.Supports rho.matrix sigma.matrix) :
    rho.relativeEntropy sigma =
      (relativeEntropyPSDReferenceTraceLogFinite rho sigma.matrix sigma.pos hSupport : EReal) := by
  simp [relativeEntropy, hSupport]

end State

variable {a : Type u} [Fintype a] [DecidableEq a]

end

end QIT

end

section

/- QIT.Information.Renyi.RenyiDPI.HighAlpha -/
open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State


/-- The single-outcome POVM with effect `1`, used as the terminal/discard
measurement channel in finite dimension. -/
def terminalPOVM (a : Type u) [Fintype a] [DecidableEq a] : POVM PUnit.{1} a where
  effects _ := 1
  pos _ := Matrix.PosSemidef.one
  sum_eq_one := by
    ext i j
    simp

/-- The terminal measurement channel associated with `terminalPOVM`. -/
def terminalMeasureChannel (a : Type u) [Fintype a] [DecidableEq a] : Channel a PUnit.{1} :=
  Channel.measure (terminalPOVM a)

section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator

end BeigiInputOperatorEndpoint

section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator

end BeigiClosedStripBoundedness

end State

end

end QIT

end

section

/- QIT.Information.Entropy.ConditionalEntropyConcavity -/
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

namespace Ensemble

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

omit [DecidableEq ι] in
/-- Taking the `B` marginal commutes with forming the ensemble average. -/
theorem marginalBipartiteB_averageState (E : Ensemble ι (Prod a b)) :
    E.marginalBipartiteB.averageState = E.averageState.marginalB := by
  apply State.ext
  ext b₁ b₂
  simp [marginalBipartiteB, Ensemble.averageState_matrix, State.marginalB,
    QIT.partialTraceA, Matrix.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

end Ensemble

namespace State

variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

end State

namespace Ensemble

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]

/-- The classical point mass `|x⟩⟨x|` as a density state. -/
private def classicalBasisState (x : ι) : State ι where
  matrix := Matrix.single x x (1 : ℂ)
  pos := posSemidef_single x
  trace_eq_one := by
    rw [trace_single_one, if_pos rfl]

/-- The ensemble of product states `|x⟩⟨x| ⊗ ρ_x` whose average is `E.cqState`. -/
private def cqProductEnsemble (E : Ensemble ι a) : Ensemble ι (Prod ι a) where
  probs := E.probs
  weights_sum := E.weights_sum
  states := fun x => (classicalBasisState x).prod (E.states x)

private theorem cqProductEnsemble_averageState (E : Ensemble ι a) :
    (cqProductEnsemble E).averageState = E.cqState := by
  apply State.ext
  ext xi xj
  rcases xi with ⟨x, i⟩
  rcases xj with ⟨y, j⟩
  simp [cqProductEnsemble, classicalBasisState, Ensemble.averageState_matrix,
    Ensemble.cqState_matrix, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.sum_apply]

private theorem cqProductEnsemble_state_conditionalEntropy_nonneg
    (E : Ensemble ι a) (x : ι) :
    0 ≤ ((classicalBasisState x).prod (E.states x)).conditionalEntropy := by
  have hmarg :
      ((classicalBasisState x).prod (E.states x)).marginalB = E.states x := by
    apply State.ext
    exact State.partialTraceA_prod (classicalBasisState x) (E.states x)
  rw [State.conditionalEntropy_eq, hmarg, State.vonNeumann_prod]
  have hclassical : 0 ≤ (classicalBasisState x).vonNeumann :=
    State.vonNeumann_nonneg (classicalBasisState x)
  linarith

/-- Von Neumann entropy is bounded above by the Shannon entropy of the ensemble
weights plus the average member entropy. -/
theorem vonNeumann_average_le_shannon_add_sum (E : Ensemble ι a) :
    E.averageState.vonNeumann ≤
      -(∑ x, xlog2 ((E.probs x : ℝ))) +
        ∑ x, (E.probs x : ℝ) * (E.states x).vonNeumann := by
  let F : Ensemble ι (Prod ι a) := cqProductEnsemble E
  have hconc := State.conditionalEntropy_concave (E := F)
  have hsum_nonneg :
      0 ≤ ∑ x, (F.probs x : ℝ) * (F.states x).conditionalEntropy := by
    refine Finset.sum_nonneg ?_
    intro x _
    exact mul_nonneg (NNReal.coe_nonneg _) (by
      simpa [F, cqProductEnsemble] using
        cqProductEnsemble_state_conditionalEntropy_nonneg (E := E) x)
  have hcond_nonneg : 0 ≤ F.averageState.conditionalEntropy :=
    le_trans hsum_nonneg hconc
  have havg : F.averageState = E.cqState := by
    simpa [F] using cqProductEnsemble_averageState (E := E)
  have hcond :
      F.averageState.conditionalEntropy =
        E.cqState.vonNeumann - E.averageState.vonNeumann := by
    rw [State.conditionalEntropy_eq, havg, Ensemble.cqState_marginalB_eq_averageState]
  rw [hcond, cqState_vonNeumann E] at hcond_nonneg
  linarith

end Ensemble

end

end QIT

end


