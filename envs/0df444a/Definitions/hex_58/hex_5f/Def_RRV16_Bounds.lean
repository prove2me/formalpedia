-- Prove2me | Definitions.hex_58.hex_5f.Def_RRV16_Bounds
-- name    : RRV16_Bounds
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-08T18:23:51.225606+00:00
-- url     : https://prove2.me/theorems/585f5a16-d1c5-5fa0-9183-60bd2679c3e4
-- title:
--   Accounting formulas for adaptive privacy parameters
-- statement:
--   For a realized sequence of privacy parameters this module defines the squared-parameter sum, the conditional-mean allowance, and the self-normalized radius. It specifies the filter test, both branches of the advanced odometer, and the stopped randomized-response schedules used by the lower bound.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §§5–6, Equations (6), (7), (10)–(12). https://arxiv.org/pdf/1605.08294

import Mathlib

namespace RRV16

noncomputable section

def energy (es : List ℝ) : ℝ := (es.map (fun e => e ^ 2)).sum

def drift (es : List ℝ) : ℝ :=
  (es.map (fun e => e * (Real.exp e - 1) / 2)).sum

def radius (v x ℓ : ℝ) : ℝ :=
  Real.sqrt ((v + x) * (2 + Real.log (1 + v / x)) * ℓ)

def filterAllows (E δ : ℝ) (es : List ℝ) : Prop :=
  let ℓ := Real.log (1 / δ)
  drift es + radius (energy es) (E ^ 2 / (28.04 * ℓ)) ℓ ≤ E

def advancedOdometer (n : ℕ) (δ : ℝ) (es : List ℝ) : ℝ :=
  let v := energy es
  let x := 1 / (n : ℝ) ^ 2
  drift es + if x ≤ v ∧ v ≤ 1 then
    Real.sqrt (2 * v * (Real.log (110 * Real.exp 1) + 2 * Real.log (Real.log n / δ)))
  else radius v x (Real.log (4 * (Real.log n / Real.log 2) / δ))

def stoppedSchedule (n t : ℕ) : List ℝ :=
  List.replicate t (1 / (n : ℝ)) ++ List.replicate (n - t) 0

def rrDrift (e : ℝ) : ℝ := e * (Real.exp e - 1) / (Real.exp e + 1)

end
end RRV16


