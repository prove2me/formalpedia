-- Prove2me | Definitions.hex_29.hex_28.Def_SscPacking
-- name    : SscPacking
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.869948+00:00
-- url     : https://prove2.me/theorems/2928922c-85e6-54cf-b507-7f81c267a000
-- title:
--   Bipartite edge loads and deterministic vertex labeling
-- statement:
--   The integer conditional collision score is a sum over edge pairs. The executable labeler scans the vertices, compares all candidate labels and updates its partial assignment. Ordered colliding edge pairs give the sum of squared label-class loads.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace Ssc.D1

abbrev Coloring (l r k : ℕ) := (Fin l → Fin k) × (Fin r → Fin k)

def edgeColor {l r e k : ℕ} (ends : Fin e → Fin l × Fin r) (f : Coloring l r k)
    (i : Fin e) : Fin k × Fin k := (f.1 (ends i).1, f.2 (ends i).2)

/-- The second moment of the label-pair loads counts ordered colliding edges, including diagonals. -/
def collisions {l r e k : ℕ} (ends : Fin e → Fin l × Fin r) (f : Coloring l r k) : ℕ :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
    if edgeColor ends f i = edgeColor ends f j then 1 else 0))

def labelLoad {l r e k : ℕ} (ends : Fin e → Fin l × Fin r) (f : Coloring l r k)
    (γ : Fin k × Fin k) : ℕ :=
  (Finset.univ.filter (fun i => edgeColor ends f i = γ)).card

def agreeScore {α : Type} [DecidableEq α] {k : ℕ} (f : α → Option (Fin k)) (x y : α) : ℕ :=
  if x = y then k else
    match f x, f y with
    | some a, some b => if a = b then k else 0
    | _, _ => 1

/-- k squared times the conditional expected collision count after assigning some vertices.
An edge pair queries only its endpoints. -/
def score {l r e k : ℕ} (ends : Fin e → Fin l × Fin r)
    (left : Fin l → Option (Fin k)) (right : Fin r → Option (Fin k)) : ℕ :=
  Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
    agreeScore left (ends i).1 (ends j).1 * agreeScore right (ends i).2 (ends j).2))

def bestLabel {k : ℕ} (cost : Fin k → ℕ) (fallback : Fin k) : List (Fin k) → Fin k
  | [] => fallback
  | c::cs =>
    let rest := bestLabel cost fallback cs
    if cost c ≤ cost rest then c else rest

/-- Scan each unassigned vertex once. Try every possible label for that vertex and keep
a minimizer of the integer conditional score. -/
def fillLabels {α : Type} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (cost : (α → Option (Fin k)) → ℕ) :
    List α → (α → Option (Fin k)) → (α → Option (Fin k))
  | [], f => f
  | v::vs, f =>
    if (f v).isSome then fillLabels hk cost vs f else
      let next := fun c => Function.update f v (some c)
      let c := bestLabel (fun c => cost (next c)) ⟨0,hk⟩ (List.finRange k)
      fillLabels hk cost vs (next c)

def greedyColoring {l r e : ℕ} (ends : Fin e → Fin l × Fin r) (k : ℕ) (hk : 0 < k) :
    Coloring l r k :=
  let emptyRight : Fin r → Option (Fin k) := fun _ => none
  let left := fillLabels hk (fun f => score ends f emptyRight) (List.finRange l) (fun _ => none)
  let right := fillLabels hk (fun f => score ends left f) (List.finRange r) emptyRight
  (fun v => (left v).getD ⟨0,hk⟩, fun v => (right v).getD ⟨0,hk⟩)

end Ssc.D1


