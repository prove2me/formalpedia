-- Prove2me | solution 1 for GlobalTheory.UnitaryCentreLoc.eval_det_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:33:49.360816+00:00
-- url     : https://prove2.me/submissions/7f07c306-b855-425f-b9cf-d7a8d4dd92ed

import Mathlib
set_option maxHeartbeats 400000

open scoped InnerProductSpace TensorProduct
open MeasureTheory NumberField IsDedekindDomain
open ValuativeRel IsLocalRing
noncomputable section
open Matrix
variable {E R' : Type} [Field E] [CharZero E] [CommRing R'] {n : Type} [Fintype n] [DecidableEq n]
  (σ : E →+* E) (J : Matrix n n E) (φ : E →+* R') (Z : Matrix n n R')

theorem solution (X : Matrix n n E) (t : E) :
    X.charpolyRev.eval t = (1 - t • X).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.sub_apply] <;> ring

