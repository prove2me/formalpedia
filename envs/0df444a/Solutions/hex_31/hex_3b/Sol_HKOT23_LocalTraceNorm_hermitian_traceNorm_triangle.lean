-- Prove2me | solution 1 for HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:57.677976+00:00
-- url     : https://prove2.me/submissions/6e7a5bcb-ef2a-4d5d-b6dd-9423357a6281

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_27.hex_40.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_attained
import Theorems.hex_82.hex_89.Thm_HKOT23_LocalTraceNorm_trace_pairing_contraction
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm
theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    WildeQIT.traceNorm (A+B) ≤ WildeQIT.traceNorm A+WildeQIT.traceNorm B := by
  obtain ⟨S,hS,he⟩ := HKOT23.LocalTraceNorm.hermitian_traceNorm_attained (A+B) (hA.add hB)
  rw [← he,add_mul,Matrix.trace_add]
  exact (norm_add_le _ _).trans
    (add_le_add (HKOT23.LocalTraceNorm.trace_pairing_contraction A S hS) (HKOT23.LocalTraceNorm.trace_pairing_contraction B S hS))
