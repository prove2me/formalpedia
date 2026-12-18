-- Prove2me | Definitions.hex_89.hex_a6.Def_HotellingEq_decideSec3
-- name    : HotellingEq_decideSec3
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:12.208809+00:00
-- url     : https://prove2.me/theorems/89a68ac4-3485-5ad4-a258-8a0558575cb7
-- title:
--   Lemma 5 procedure and the decision program of Theorem 5
-- statement:
--   Lemma 5's procedure for best-u(p, q) and a best response over the continuous (p, q) ∩ [0, R] (reflections of p and q in the voter locations of [p, q], sorted, evaluated at the points and midpoints), and the decision program of Theorem 5: Algorithm 5's table over the positions χ ∪ {±∞}, with best-u in C1 computed by Lemma 5 and the value list made of all triple utilities and all such best-u values. Voters are read once from the input; every operation costs 1. arXiv:2412.12523v2, PDF pp. 9, 21-22.
-- source:
--   arXiv:2412.12523v2, §3 algorithm

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance
import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open Counted

/-!
# Section 3 programs: Lemma 5's best response and the decision procedure of Theorem 5
(PDF pp. 9, 21-22)

The voters are read once from the input as the sorted list of pairs `(p, F(p))`; then every
arithmetic operation and comparison costs `1` ("Turing model" of PDF p. 7, read as a unit-cost
count of operations, as every count in the paper).
-/

/-- The voters `(p, F(p))`, `p ∈ Pv` in increasing order. -/
def voterList (I : IntInstance) : List (ℝ × ℝ) :=
  (I.Pv.sort (· ≤ ·)).map (fun p : ℕ => ((p : ℝ), ((I.F p : ℕ) : ℝ)))

/-- Reading the voters from the input: one step per voter location. -/
def voterListC (I : IntInstance) : Counted (List (ℝ × ℝ)) := ⟨voterList I, I.Pv.card⟩

/-- `u(z, {l, z, r})` for integral voters: a voter location strictly inside the region of `z`
contributes `F(p)`, one at a switching point `F(p)/2`. -/
def util3C (vl : List (ℝ × ℝ)) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) : Counted ℝ := do
  let lo ← botElim l (pure (none : Option ℝ)) (fun x => do
    let s ← add x z
    let a ← div s 2
    pure (some a))
  let hi ← topElim r (pure (none : Option ℝ)) (fun y => do
    let s ← add z y
    let b ← div s 2
    pure (some b))
  sumL vl (fun v => do
    let inL ← match lo with
      | none => pure true
      | some a => lt a v.1
    let onL ← match lo with
      | none => pure false
      | some a => eq v.1 a
    let inR ← match hi with
      | none => pure true
      | some b => lt v.1 b
    let onR ← match hi with
      | none => pure false
      | some b => eq v.1 b
    if onL || onR then div v.2 2 else if inL && inR then pure v.2 else pure 0)

/-- The first pair with the largest first coordinate (`none` for the empty list). -/
def argmaxC : List (ℝ × ℝ) → Counted (Option (ℝ × ℝ))
  | [] => pure none
  | a :: l => do
      let o ← argmaxC l
      match o with
      | none => pure (some a)
      | some b => do
          let c ← le b.1 a.1
          pure (some (if c then a else b))

/-- **Lemma 5's procedure** (PDF p. 21) on the interval between `p` and `q` (`±∞` allowed):
`P′v = Pv ∩ [lo, hi]` with `lo = p` (or `0`) and `hi = q` (or `R`);
`X = sorted((B(p, P′v) ∪ B(q, P′v) ∪ {lo, hi}) ∩ [lo, hi])`; evaluate `u(z, {p, z, q})` at the
points of `X` and at the midpoints of consecutive points that lie in `(p, q)`; output
`(best-u(p, q), best-r(p, q))`, or `none` if no such point exists. -/
def bestResp3 (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    Counted (Option (ℝ × ℝ)) := do
  let lo : ℝ := botElim p 0 id
  let hi : ℝ := topElim q R id
  let inside ← filterL vl (fun v => do
    let a ← le lo v.1
    let b ← le v.1 hi
    pure (a && b))
  let rl ← botElim p (pure ([] : List ℝ)) (fun x => mapL inside (fun v => do
    let t ← mul 2 v.1
    sub t x))
  let rr ← topElim q (pure ([] : List ℝ)) (fun y => mapL inside (fun v => do
    let t ← mul 2 v.1
    sub t y))
  let X0 ← filterL (lo :: hi :: (rl ++ rr)) (fun y => do
    let a ← le lo y
    let b ← le y hi
    pure (a && b))
  let X ← sortC X0
  let mids ← mapL (X.zip X.tail) (fun ab => do
    let s ← add ab.1 ab.2
    div s 2)
  let cands ← filterL (X ++ mids) (fun z => do
    let a ← ltBot p z
    let b ← ltTop z q
    pure (a && b))
  let scored ← mapL cands (fun z => do
    let u ← util3C vl p z q
    pure (u, z))
  argmaxC scored

/-- Lemma 5's procedure on an instance, including reading the voters. -/
def lemma5Proc (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ) : Counted (Option (ℝ × ℝ)) := do
  let vl ← voterListC I
  bestResp3 vl (I.R : ℝ) p q

/-- The points of `χ` generated from `x ± k/2^m`, `x ∈ {0, …, R}`, `k ∈ {0, …, 2m}`, kept if in
`[0, R]` (a list; a point may be listed more than once). -/
def chiC (R m : ℕ) : Counted (List ℝ) := do
  let pw ← powTwo m
  let L ← mapL ((List.range (R + 1)).flatMap fun x => (List.range (2 * m + 1)).map fun k => (x, k))
    (fun xk => do
      let q ← div (xk.2 : ℝ) pw
      let a ← add (xk.1 : ℝ) q
      let b ← sub (xk.1 : ℝ) q
      filterL [a, b] (fun y => do
        let c ← le 0 y
        let d ← le y (R : ℝ)
        pure (c && d)))
  pure L.flatten

/-- `best-u(p, q)` over the continuous `(p, q) ∩ [0, R]` by Lemma 5 (`0` if empty). -/
def bestU3C (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) : Counted ℝ := do
  let o ← bestResp3 vl R p q
  pure ((o.map Prod.fst).getD 0)

/-- **The decision procedure of Theorem 5** (PDF pp. 9, 21): Algorithm 5's table over the
positions `P̂c = χ` (with `±∞`), condition C1 computing `best-u(s_{i−1}, s_{i+1})`,
`best-u(s_{i−1}, s_i)`, `best-u(s_i, s_{i+1})` over the continuous interval by Lemma 5, and the
index list `V̂` of `min-u, max-d` made of every utility `u(z, {l, z, r})`, `l < z < r` in
`χ ∪ {±∞}`, together with every such `best-u(l, r)`. -/
def decideSec3 (I : IntInstance) (m : ℕ) : Counted Bool := do
  let P ← chiC I.R m
  let vl ← voterListC I
  let tri ← valsC P (util3C vl)
  let bvs ← mapL ((leftDom P).flatMap fun l => (rightDom P).map fun r => (l, r))
    (fun lr => bestU3C vl (I.R : ℝ) lr.1 lr.2)
  finalTest
    { pos := P
      vals := tri ++ bvs
      cell := cellC1 (util3C vl) (bestU3C vl (I.R : ℝ))
      link := linkC2 } m

end HotellingEq


