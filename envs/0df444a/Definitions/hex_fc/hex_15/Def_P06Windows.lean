-- Prove2me | Definitions.hex_fc.hex_15.Def_P06Windows
-- name    : P06Windows
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:21:59.227055+00:00
-- url     : https://prove2.me/theorems/fc15246d-ff43-5782-ab72-e0f66c05b075
-- title:
--   Frozen four-partite triangle inventory and its physical overlap interfaces
-- statement:
--   A seven-column menu of 180 allowed triples on the fixed 150-edge graph. Vertices are part-coordinate pairs; triangles are local to a single translated menu. A packing uses no edge twice. Interface lists expose the overlapping physical edges: both common columns at stride five and just one at stride six.
-- source:
--   P06 frozen-window calculations, 12 December 2026 at 08:43 and 12:03 UTC; alternative integer charging proof of all upper bounds.

import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Subperm

namespace P06Windows

/-- Vertices have code 7·part + local coordinate, in increasing part order.
    This list freezes the 180 permitted triangles on the 150-edge inventory;
    a triangle using edges from more than one window is not permitted. -/
abbrev Tri := ℕ × ℕ × ℕ
abbrev Pack := List Tri

def menu : Pack :=
  [(0,7,14),(0,7,21),(0,9,15),(0,9,16),(0,9,17),(0,9,21),(0,11,16),(0,11,17),
   (0,13,17),(0,14,21),(0,16,21),(1,8,15),(1,8,16),(1,8,22),(1,8,23),(1,10,16),
   (1,10,17),(1,10,22),(1,10,23),(1,12,17),(1,14,23),(1,15,22),(1,16,23),(1,17,22),
   (2,7,14),(2,7,22),(2,7,23),(2,7,24),(2,9,15),(2,9,16),(2,9,17),(2,9,18),
   (2,9,22),(2,9,23),(2,9,24),(2,9,25),(2,11,16),(2,11,17),(2,11,18),(2,11,23),
   (2,11,24),(2,11,25),(2,13,17),(2,13,18),(2,14,23),(2,14,25),(2,15,22),(2,15,24),
   (2,16,23),(2,16,25),(2,17,22),(2,17,24),(2,18,23),(2,18,25),(3,8,15),(3,8,16),
   (3,8,23),(3,8,24),(3,10,16),(3,10,17),(3,10,18),(3,10,23),(3,10,24),(3,10,25),
   (3,12,17),(3,12,18),(3,12,25),(3,12,26),(3,14,23),(3,14,25),(3,14,27),(3,15,24),
   (3,15,26),(3,16,23),(3,16,25),(3,16,27),(3,17,24),(3,17,26),(3,18,23),(3,18,25),
   (3,18,27),(4,7,23),(4,7,24),(4,9,16),(4,9,17),(4,9,18),(4,9,23),(4,9,24),
   (4,9,25),(4,11,16),(4,11,17),(4,11,18),(4,11,19),(4,11,23),(4,11,24),(4,11,25),
   (4,11,26),(4,13,17),(4,13,18),(4,13,19),(4,13,27),(4,16,23),(4,16,25),(4,16,27),
   (4,17,24),(4,17,26),(4,18,23),(4,18,25),(4,18,27),(4,19,24),(4,19,26),(5,8,24),
   (5,10,18),(5,10,19),(5,10,24),(5,10,25),(5,12,18),(5,12,19),(5,12,25),(5,12,26),
   (5,18,25),(5,18,27),(5,19,24),(5,19,26),(6,7,24),(6,9,24),(6,9,25),(6,11,20),
   (6,11,24),(6,11,25),(6,11,26),(6,13,20),(6,13,27),(6,20,25),(6,20,27),(7,14,21),
   (7,14,23),(8,15,22),(8,15,24),(8,16,21),(8,16,23),(9,15,22),(9,15,24),(9,16,21),
   (9,16,23),(9,16,25),(9,17,22),(9,17,24),(9,18,21),(9,18,23),(9,18,25),(10,16,21),
   (10,16,23),(10,16,25),(10,17,22),(10,17,24),(10,18,21),(10,18,23),(10,18,25),(10,19,22),
   (10,19,24),(10,20,21),(10,20,23),(10,20,25),(11,16,23),(11,16,25),(11,17,24),(11,17,26),
   (11,18,23),(11,18,25),(11,19,24),(11,19,26),(11,20,23),(11,20,25),(12,17,26),(12,18,25),
   (12,19,26),(12,20,25),(13,18,27),(13,20,27)]

def edges (t : Tri) : List ℕ :=
  [28*t.1 + t.2.1, 28*t.1 + t.2.2, 28*t.2.1 + t.2.2]

def Legal (p : Pack) : Prop := (∀ t ∈ p, t ∈ menu) ∧ (p.flatMap edges).Nodup

/-- Only edges within a single common column occur in both inventories at
    the specified strides. Remove the column offset to compare part pairs. -/
def boundary (c : ℕ) (p : Pack) : List ℕ :=
  (((p.flatMap edges).filter fun e => e/28%7 == c && e%28%7 == c).map fun e => e-29*c)

def Fits (a b : ℕ) (p q : Pack) : Prop := ∀ e ∈ boundary a p, e ∉ boundary b q

def PairScore (v : ℕ) : Prop := ∃ p q, Legal p ∧ Legal q ∧
  Fits 5 0 p q ∧ Fits 6 1 p q ∧ v = p.length + q.length

/-- Each step appends a translated packing at stride six. The incoming
    state is the last window before the segment; the empty state frees the
    left boundary. Closing the state enforces the cyclic wrap interface. -/
inductive Chain : ℕ → Pack → Pack → ℕ → Prop where
  | nil (p : Pack) : Chain 0 p p 0
  | step {n k : ℕ} {p q r : Pack} : Chain n p q k → Legal r → Fits 6 0 q r →
      Chain (n+1) p r (k+r.length)

def PathScore (n v : ℕ) : Prop := ∃ p, Chain n [] p v
def CycleScore (n v : ℕ) : Prop := ∃ p, Legal p ∧ Chain n p p v

def Maximum (S : ℕ → Prop) (v : ℕ) : Prop := S v ∧ ∀ w, S w → w ≤ v

def Spectrum : Prop := Maximum PairScore 86 ∧
  (∀ n : ℕ, 1 ≤ n → Maximum (PathScore n) (43*n+1)) ∧
  (∀ n : ℕ, 6 ≤ n → Maximum (CycleScore n) (43*n))

end P06Windows


