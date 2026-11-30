-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Grp.Tri.inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:43:30.557317+00:00
-- url     : https://prove2.me/submissions/dc48145a-4a5b-4d44-95ff-8f2a3a158609

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}

theorem solution {x y : Matrix n n R} (hx : Tri e f (x - 1)) (h : y * x = 1) : Tri e f (y - 1) := by
  set u := x - 1 with hu
  have hxy : x * y = 1 := mul_eq_one_comm.mp h
  have hw1 : y - 1 = -(y * u) := by
    rw [hu, Matrix.mul_sub, h, Matrix.mul_one]; abel
  have hw2 : y - 1 = -(u * y) := by
    rw [hu, Matrix.sub_mul, hxy, Matrix.one_mul]; abel
  have huuf : u * u * f = 0 := hx.mf hx
  have hyuf : y * (u * f) = u * f := by
    have hy : y = 1 - y * u := by
      calc y = (y - 1) + 1 := by abel
        _ = -(y * u) + 1 := by rw [hw1]
        _ = 1 - y * u := by abel
    calc y * (u * f) = (1 - y * u) * (u * f) := by rw [← hy]
      _ = u * f - y * (u * u * f) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = u * f := by rw [huuf, Matrix.mul_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hw1, Matrix.neg_mul, Matrix.mul_assoc, hx.h1, Matrix.mul_zero, neg_zero]
  · have hwf : (y - 1) * f = -(u * f) := by
      rw [hw1, Matrix.neg_mul, Matrix.mul_assoc, hyuf]
    rw [hwf, Matrix.mul_neg, hx.h2]
  · rw [hw2, Matrix.mul_neg, ← Matrix.mul_assoc, hx.h3]

