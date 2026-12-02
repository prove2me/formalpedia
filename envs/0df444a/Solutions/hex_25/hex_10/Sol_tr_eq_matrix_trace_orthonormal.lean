-- Prove2me | solution 1 for tr_eq_matrix_trace_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:18.474524+00:00
-- url     : https://prove2.me/submissions/debf2ba1-ed9b-4ea8-8ee5-8bfde88a0ccf

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ℋ : Type u} [Qudit ℋ]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ) (T : L ℋ) :
    Tr T = Matrix.trace (LinearMap.toMatrixOrthonormal b T) := by
  simpa [QuantumState.Tr, LinearMap.toMatrixOrthonormal] using
    (LinearMap.trace_eq_matrix_trace (R := ℂ) (b := b.toBasis) (f := T))
