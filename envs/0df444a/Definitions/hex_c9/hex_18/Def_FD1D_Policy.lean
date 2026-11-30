-- Prove2me | Definitions.hex_c9.hex_18.Def_FD1D_Policy
-- name    : FD1D_Policy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:48:49.42517+00:00
-- url     : https://prove2.me/theorems/c9187fce-a52d-5e15-b254-e244d7b2e66d
-- title:
--   Policy
-- statement:
--   Definitions and structural lemmas for Policy, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
namespace FD1D
noncomputable section
namespace HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
def childHazard (a h : ℝ) (x y : ℕ) (side : Fin 2) : ℝ :=
  if side = 0 then hL a h x y else hR a h x y
def hazard (I : AggregatedInventory L m) (a : ℝ) :
    ∀ d, DyadicNode d → ℝ
  | 0, _ => 1 / (m : ℝ)
  | d + 1, w =>
      let z := (childrenEquiv d).symm w
      childHazard a (hazard I a d z.1)
        (I.count (d + 1) (leftChild z.1))
        (I.count (d + 1) (rightChild z.1)) z.2
def inventory (I : AggregatedInventory L m) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  I.count d v
def splitLeft (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  dL a (I.count (d + 1) (leftChild v))
    (I.count (d + 1) (rightChild v))
def splitRight (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  dR a (I.count (d + 1) (leftChild v))
    (I.count (d + 1) (rightChild v))
def deletionMass (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  inventory I d v * hazard I a d v
def intervalMass (d : ℕ) (v : DyadicNode d) : ℝ :=
  nodeMass d v
def discrepancy (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  (intervalMass d v - deletionMass I a d v) / a
def regularizedMass (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  intervalMass d v / (inventory I d v + a)
def bellmanY (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  regularizedMass I a d v / hazard I a d v
def bellmanWeight (y : ℝ) : ℝ :=
  (1 + 7 * y ^ 3) / 12
def bellmanFunction (h t y : ℝ) : ℝ :=
  bellmanWeight y * (t - y * h) *
    (2 * h - t - (3 / 2 : ℝ) * y * h)
def bellmanValue (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  bellmanFunction (hazard I a d v) (discrepancy I a d v)
    (bellmanY I a d v)
def imbalance (I : AggregatedInventory L m) (a : ℝ) (d : ℕ)
    (v : DyadicNode d) : ℝ :=
  deletionMass I a (d + 1) (leftChild v) -
    deletionMass I a (d + 1) (rightChild v)
def LocalBellmanHypothesis (I : AggregatedInventory L m) (a : ℝ) : Prop :=
  ∀ d, d < L → ∀ v,
    childAverage
          (fun d v => discrepancy I a d v * regularizedMass I a d v) d v +
        childAverage (bellmanValue I a) d v - bellmanValue I a d v ≥
      (childAverage (fun d v => (hazard I a d v) ^ 2) d v -
        (hazard I a d v) ^ 2) / 100
end HierarchicalPolicy
end
end FD1D


