-- Prove2me | Definitions.hex_43.hex_83.Def_RRV16_Interaction
-- name    : RRV16_Interaction
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-08T18:22:56.362578+00:00
-- url     : https://prove2.me/theorems/43837ec1-132d-52cc-8284-1fdb24f45325
-- title:
--   Adaptive pure-DP experiments and transcript privacy loss
-- statement:
--   A discrete randomized analyst carries a seed and chooses the next pair of neighboring output laws and its nonnegative privacy parameter from the observations so far. The two worlds share the seed distribution. The filter checks the proposed parameter before sampling. The odometer bounds the absolute transcript log-likelihood ratio under world zero, and the filter bounds it under each world.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §3.1, Algorithms 1 and 3, Definitions 3.1–3.2. https://arxiv.org/pdf/1605.08294

import Mathlib

namespace RRV16

noncomputable section

/-- A history specifies the pair of neighboring output laws in the next round. -/
structure PureGame (Y : Type) where
  eps : List Y → ℝ
  eps_nonneg : ∀ h, 0 ≤ eps h
  law : Bool → List Y → PMF Y
  pure_dp : ∀ b h y, law b h y ≤ ENNReal.ofReal (Real.exp (eps h)) * law (!b) h y

def schedule {Y : Type} (G : PureGame Y) (h : List Y) : List ℝ :=
  (List.range h.length).map (fun i => G.eps (h.take i))

/-- Start at h with k rounds left. Check the proposed cost before drawing an output. -/
def run {Y : Type} (G : PureGame Y) (allow : List ℝ → Prop) (b : Bool) :
    ℕ → List Y → PMF (List Y)
  | 0, h => PMF.pure h
  | k + 1, h => by
      classical
      exact if allow (schedule G h ++ [G.eps h]) then
        (G.law b h).bind (fun y => run G allow b k (h ++ [y]))
      else PMF.pure h

def view {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) : PMF (S × List Y) :=
  seed.bind (fun s => (run (G s) allow b k []).map (fun h => (s, h)))

/-- On a point possible only in one world the absolute loss is infinite.
Common null points have no effect on a failure probability. -/
def absLoss {V : Type} (p q : PMF V) (v : V) : WithTop ℝ := by
  classical
  exact if (p v = 0) ↔ (q v = 0) then
    ↑|Real.log ((p v).toReal / (q v).toReal)| else ⊤

def IsOdometer (k : ℕ) (δ : ℝ) (O : List ℝ → WithTop ℝ) : Prop :=
  ∀ (S Y : Type) (seed : PMF S) (G : S → PureGame Y),
    let p := view seed G (fun _ => True) false k
    let q := view seed G (fun _ => True) true k
    p.toOuterMeasure {v | O (schedule (G v.1) v.2) < absLoss p q v} ≤ ENNReal.ofReal δ

def IsFilter (k : ℕ) (E δ : ℝ) (allow : List ℝ → Prop) : Prop :=
  ∀ (S Y : Type) (seed : PMF S) (G : S → PureGame Y) (b : Bool),
    let p := view seed G allow b k
    let q := view seed G allow (!b) k
    p.toOuterMeasure {v | (E : WithTop ℝ) < absLoss p q v} ≤ ENNReal.ofReal δ

end
end RRV16


