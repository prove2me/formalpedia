-- Prove2me | Definitions.hex_b7.hex_c6.Def_P12_AlignedPlacementModel
-- name    : P12_AlignedPlacementModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:24:57.821827+00:00
-- url     : https://prove2.me/theorems/b7c627b1-9b17-58b3-b91c-082c664eeedc
-- title:
--   Fixed-order placement with width-aligned starts
-- statement:
--   Starting at a natural-number endpoint e, place each positive width w in list order at a multiple j·w at least as large as the current endpoint. The next endpoint is j·w + w. The empty list leaves the endpoint unchanged. The greedy rule uses the least eligible multiple at each step.
-- source:
--   Historical P13 workbench B/P12-aligned-placement-203800/Proof.lean, P12Aligned.greedyLower, greedyAttains and fourThenFive (SHA-256 f863bbdfe727f3f0d84fc74fab3fa8a57aaaa917b546ee00f5711993ae52519e). Scope from README.md. Same-start minimality specializes greedyLower to e′ = e.

import Std

namespace P12Aligned

def align (w e : Nat) : Nat := ((e + w - 1) / w) * w

def greedy : List Nat → Nat → Nat
  | [], e => e
  | w :: ws, e => greedy ws (align w e + w)

inductive Placement : List Nat → Nat → Nat → Prop
  | nil (e : Nat) : Placement [] e e
  | cons {w ws e j f} (hw : 0 < w) (hj : e ≤ j * w)
      (tail : Placement ws (j * w + w) f) : Placement (w :: ws) e f

def Statement : Prop :=
  (∀ {ws e f}, Placement ws e f → ∀ e' ≤ e, greedy ws e' ≤ f) ∧
  (∀ ws : List Nat, (∀ w ∈ ws, 0 < w) → ∀ e,
    Placement ws e (greedy ws e) ∧ ∀ f, Placement ws e f → greedy ws e ≤ f) ∧
  (greedy [2, 1, 1] 0 = 4 ∧ greedy [1, 2, 1] 0 = 5)

end P12Aligned


