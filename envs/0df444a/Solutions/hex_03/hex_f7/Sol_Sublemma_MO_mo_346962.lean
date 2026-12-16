-- Prove2me | solution 1 for Sublemma.MO.mo_346962
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:17.499691+00:00
-- url     : https://prove2.me/submissions/9c708d54-941c-48b2-b8ae-d85a355a2586

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_28.hex_2c.Def_Sublemma_Defs_mo_346962

set_option autoImplicit false

open Sublemma.Defs.mo_346962
open Problem

theorem solution : ∀ P Q S : Matrix (Fin 2) (Fin 2) ℝ,
    P * Q = 1 → Q * P = 1 → S.transpose = S → S = Q * T * P → False := by
  intro P Q S hPQ hQP hS hSdef
  have htr : S.trace = 0 := by
    rw [hSdef, Matrix.trace_mul_cycle, hPQ, one_mul]
    simp [T, Matrix.trace_fin_two]
  have h1 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hT : T.det = 1 := by simp [T, Matrix.det_fin_two]
  have hdet : S.det = 1 := by
    rw [hSdef, Matrix.det_mul, Matrix.det_mul]
    calc Q.det * T.det * P.det = T.det * (P.det * Q.det) := by ring
      _ = 1 := by rw [hT, h1, one_mul]
  have h01 : S 0 1 = S 1 0 := by
    have := congrFun (congrFun hS 1) 0
    rwa [Matrix.transpose_apply] at this
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, h01] at hdet
  have h11 : S 1 1 = -S 0 0 := by linarith
  rw [h11] at hdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 1 0)]
