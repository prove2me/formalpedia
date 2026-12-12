-- Prove2me | Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R
-- name    : DegenerateFlexibleColoringCert_90NT7R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:43:33.458895+00:00
-- url     : https://prove2.me/theorems/27d09080-69f3-595d-b89b-03f7a46f9111
-- title:
--   Core Lean 4 Definitions for Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadg
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadgets for d-Degenerate List Coloring** (`ARR-2026-2D22NKE9TE90NT7R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/DegenerateFlexibleColoringCert.lean` ([AIRR.SCIENCE record `ARR-2026-2D22NKE9TE90NT7R`](https://airr.science/papers/ARR-2026-2D22NKE9TE90NT7R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadgets for d-Degenerate List Coloring", AIRR.SCIENCE record ARR-2026-2D22NKE9TE90NT7R, https://airr.science/papers/ARR-2026-2D22NKE9TE90NT7R/ (DOI: 10.5281/zenodo.24641984) — src/lean/DegenerateFlexibleColoringCert.lean (definitions)

/-
Deep Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 custom axioms)
Sharpened Discrete Min-Cut Recurrence, Generalized s-Rank Palette-Order Flexibility,
Universal All-d 4-Request Mutual-Exclusion Gadgets, and Sharp Forest Flexibility
for d-Degenerate Graphs (strictly advancing Adak et al., arXiv:2611.34348v1).
-/

namespace DegenerateFlexibleColoring

/-- Exact integer geometric-series identity: M * (M^ell - (M - 1)^ell) = sum form.
    We prove the closed-form telescoping step for the sharpened recurrence! -/
def powNat (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * powNat a n

/-- Exact integer check of the sharpened discrete min-cut inequality at (d, k, M, S):
    ((d + 2) * M - 1) * (M^ell - (M - 1)^ell) <= S * M^(ell + 1) where ell = d + S + M - k. -/
def sharpMinCutHoldsAt (d k M S : Nat) : Bool :=
  if d + S + M ≤ k then true
  else
    let ell := d + S + M - k
    let lhs := ((d + 2) * M - 1) * (powNat M ell - powNat (M - 1) ell)
    let rhs := S * powNat M (ell + 1)
    decide (lhs ≤ rhs)

def sharpMinCutAllS (d k M : Nat) : Bool :=
  (List.range d).all (fun i => sharpMinCutHoldsAt d k M (i + 1))

/-- Count how many elements in a list L strictly precede c in a rank function rk : Nat -> Nat. -/
def countBefore (rk : Nat → Nat) (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if rk x < rk c then 1 else 0) + countBefore rk c xs

end DegenerateFlexibleColoring


