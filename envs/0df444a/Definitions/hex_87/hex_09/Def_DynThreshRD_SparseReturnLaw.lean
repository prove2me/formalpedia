-- Prove2me | Definitions.hex_87.hex_09.Def_DynThreshRD_SparseReturnLaw
-- name    : DynThreshRD_SparseReturnLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:30.871876+00:00
-- url     : https://prove2.me/theorems/870903fb-2cc0-5dfe-91af-a26214b52bfe
-- title:
--   Joint discounted returns at a forced visit
-- statement:
--   With the current action fixed at $a$, the discounted outcome is determined by the initial label. The discounted treatment equals $a$ plus the discounted action at the scheduled visit if it is strictly in the future. Pushing the potential visit mark forward by these two functions gives the explicit joint return law. At period zero the label itself is drawn from its geometric distribution.
-- source:
--   Single-visit counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.5 (C.32) and Theorem 5.

import Definitions.hex_6c.hex_0c.Def_DynThreshRD_SparsePaths
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace DynThreshRD.SparseDesign

/-- Work with the two full discounted responses in the order outcome, treatment. -/
def returns (t : ℕ) (ω : ℕ → Obs) : ℝ × ℝ :=
  (retFrom ⊤ (1/2) .Y t ω,retFrom ⊤ (1/2) .A t ω)

/-- Discounted outcome return for a visit at or after t, including the initial
outcome label when the forced period is zero. -/
def resultY (t j : ℕ) : ℝ :=
  (if t = 0 then (j:ℝ) else 0) +
  (if t ≤ slot j then (1/2:ℝ)^(slot j-t) * signal j else 0)

/-- Forced treatment a at t, followed by the single scheduled treatment strictly
after t if the unit has yet to attend. -/
def resultA (t j : ℕ) (a : Bool) (x : EReal) : ℝ :=
  bval a + (if t < slot j then (1/2:ℝ)^(slot j-t) * bval (thr 0 x) else 0)

def markReturns (t j : ℕ) (a : Bool) (x : EReal) : ℝ × ℝ := (resultY t j,resultA t j a x)
def returnLaw : (t : ℕ) → PHist t → Bool → Measure (ℝ × ℝ)
  | 0, _, a => geom.bind (fun j => (scheduled j).map (markReturns 0 j a))
  | t+1, s, a => (scheduled ⌊first s⌋₊).map (markReturns (t+1) ⌊first s⌋₊ a)

end DynThreshRD.SparseDesign


