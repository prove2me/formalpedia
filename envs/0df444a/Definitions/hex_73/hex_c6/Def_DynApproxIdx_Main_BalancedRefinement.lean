-- Prove2me | Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement
-- name    : DynApproxIdx_Main_BalancedRefinement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:02:25.351801+00:00
-- url     : https://prove2.me/theorems/73c6f85b-1f72-56fc-a735-bcd37f1c027b
-- title:
--   Two-phase interval refinement and its interval-inspection count
-- statement:
--   On input $k,m,\lambda$ and an interval-weight function, descend through the weights and binary-search for shortest prefixes attaining the current weight. Phase one splits off such a prefix when the suffix has the same weight. Phase two splits a stable interval on either side of the final symbol of its attaining prefix. The reference evaluation returns the ordered output, its top weight, and the total number of interval inspections.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, Lemma 6.1 and Claim 6.2, pp. 22–23 (PDF pp. 24–25). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_db.hex_e1.Def_DynApproxIdx_Main_Oracle

namespace DynApproxIdx.Main.BalancedRefinement

abbrev Seg := ℕ × ℕ
abbrev wt (f : ℕ → ℕ → ℕ) (I : Seg) := f I.1 I.2

/-- Lower-bound search on the closed interval of candidate right endpoints. -/
def firstTrue (p : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | n + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if p mid then firstTrue p lo mid n else firstTrue p (mid + 1) hi n
    else lo

/-- The right endpoint of the shortest prefix of `I` attaining the weight of `I`. -/
def pivot (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) :=
  firstTrue (fun j => decide (wt f I ≤ f I.1 j)) (I.1 + 1) I.2 (Nat.clog 2 m)

def canSplit (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : Prop :=
  let p := pivot m f I
  p < I.2 ∧ f p I.2 = wt f I

instance (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : Decidable (canSplit m f I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def keepPiece (a b : ℕ) : List Seg := if a < b then [(a, b)] else []

/-- Split on either side of the final symbol of the shortest attaining prefix. -/
def smaller (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : List Seg :=
  let p := pivot m f I
  keepPiece I.1 (p - 1) ++ [(p - 1, p)] ++ keepPiece p I.2

/-- Process one weight. A successful split places its minimal prefix directly in the
stable list. Only the suffix needs to be examined again. -/
def scan (k m : ℕ) (f : ℕ → ℕ → ℕ) (todo held : List Seg) : ℕ → List Seg × ℕ
  | 0 => (todo ++ held, 0)
  | n + 1 =>
    if k < todo.length + held.length then (todo ++ held, 0)
    else match todo with
      | [] => (held, 0)
      | I :: rest =>
        let next := if canSplit m f I then
          let p := pivot m f I
          scan k m f ((p, I.2) :: rest) ((I.1, p) :: held) n
        else scan k m f rest (I :: held) n
        (next.1, next.2 + 1)

/-- The active intervals after phase one. -/
abbrev grow (k m : ℕ) (f : ℕ → ℕ → ℕ) (todo held : List Seg) (n : ℕ) :=
  (scan k m f todo held n).1

/-- The result contains the interval list, the top weight, and the number of interval
inspections in the two phases. Filtering specifies the order in a weight bucket. The
final stable sort specifies the order in which to emit lower buckets. -/
def refineLevels (k m : ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ) (L : List Seg) : (List Seg × ℕ) × ℕ :=
  let top := L.filter (fun I => decide (wt f I = w))
  let rest := L.filter (fun I => !decide (wt f I = w))
  let (F, visits) := scan k m f top [] (k + 1)
  if k < F.length then ((F ++ rest.mergeSort (fun a b => decide (wt f b ≤ wt f a)), w), visits)
  else match w with
    | 0 => ((F ++ rest, 0), visits)
    | h + 1 =>
      let next := refineLevels k m f h (F.flatMap (smaller m f) ++ rest)
      (next.1, visits + F.length + next.2)
termination_by w

abbrev levels (k m : ℕ) (f : ℕ → ℕ → ℕ) (w : ℕ) (L : List Seg) :=
  (refineLevels k m f w L).1

/-- Run both phases starting with the entire input interval. -/
def run (k m lam : ℕ) (f : ℕ → ℕ → ℕ) := refineLevels k m f lam [(0, m)]

end DynApproxIdx.Main.BalancedRefinement


