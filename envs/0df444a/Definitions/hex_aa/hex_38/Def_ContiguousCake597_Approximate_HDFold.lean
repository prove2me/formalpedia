-- Prove2me | Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold
-- name    : ContiguousCake597_Approximate_HDFold
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:05.142002+00:00
-- url     : https://prove2.me/theorems/aa3882fb-56dc-4aab-a704-7a11a51ed84e
-- title:
--   Iterated snake folding of StrongSperner instances to width 8
-- statement:
--   This file defines snake folding of StrongSperner instances.
--
--   **One fold.** One fold of dimension $i$ of width $W$ proceeds in three steps:
--   1. Pad the width to $3s+1$, where $s=\lfloor (W+1)/3\rfloor$, by clamping.
--   2. Replace dimension $i$ by a dimension of width $s+3$.
--   3. Add a new dimension of width $8$.
--
--   The $(j,m)$-plane of the two dimensions carries a snake. Band cells map back to the old coordinate $t\in[1,3s+1]$ through an explicit cell map. Cap cells take boundary labels. The new dimension is labelled by an explicit sign pattern $\sigma(s,j,m)$.
--
--   **Iteration.** `foldPlan` folds each dimension $\lceil\log_3\rceil$-many times until its width is at most $8$. A final padding then sets every width to $8$. `unfoldAll` composes the back maps.
-- source:
--   Snake embedding of Deligkas–Fearnley–Hollender–Melissourgos, Constant inapproximability for PPA, arXiv:2201.10011 (STOC 2022), §4 (folding a dimension into a width-8 snake), adapted from Tucker to StrongSperner labelings; used by DFHM arXiv:2209.15149 Remark 3 (StrongSperner hardness for small M)

import Definitions.hex_00.hex_1b.Def_ContiguousCake597_Approximate_HDTypes

namespace ContiguousCake597.Approximate.HD

/-! ## The snake in the `(j, m)`-plane, `j ∈ [1, s+3]`, `m ∈ [1, 8]` -/

/-- Cell map: the old (padded) coordinate `t ∈ [1, 3s+1]` of a band cell, `0` for a cap cell. -/
def fcell (s j m : ℕ) : ℕ :=
  if m = 2 ∨ m = 3 then
    (if 1 ≤ j ∧ j ≤ s + 1 then j else if j = s + 2 then s + 1 else 0)
  else if m = 4 ∨ m = 5 then
    (if j = s + 2 then s + 2 else if 3 ≤ j ∧ j ≤ s + 1 then 2 * s + 3 - j
      else if j = 2 then 2 * s else 0)
  else if m = 6 ∨ m = 7 then
    (if j = 2 then 2 * s + 1 else if 3 ≤ j ∧ j ≤ s + 3 then 2 * s - 2 + j else 0)
  else 0

/-- The label `σ` of the new dimension. Caps: bottom cap `B` is `true`, top cap `T` is `false`. -/
def fsig (s j m : ℕ) : Bool :=
  if fcell s j m = 0 then decide (m ≤ 1 ∨ (s + 3 ≤ j ∧ m ≤ 5))
  else if m = 2 then true
  else if m = 3 ∨ m = 4 then decide (j = s + 2)
  else if m = 5 ∨ m = 6 then decide (3 ≤ j)
  else false

/-- New width of a folded dimension of width `W`: `s + 3` with `s = (W+1)/3`
(padded width `W' = 3s+1 ≥ W`, padding = copies of ray `W` on the right). -/
def fstep (W : ℕ) : ℕ := (W + 1) / 3 + 3

/-- Width of dimension `i` (0 if out of range). -/
def wAt (I : SSInst) (i : ℕ) : ℕ := if h : i < I.N then I.w ⟨i, h⟩ else 0

/-- Coordinate `i` of a point of the folded instance (0 if out of range). -/
def xAt {n : ℕ} (x : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then x ⟨i, h⟩ else 0

/-- Back map of one fold of dimension `i`: `x_i := min t W`, other old coordinates copied. -/
def backFold (I : SSInst) (i : ℕ) (x : Fin (I.N + 1) → ℕ) : Fin I.N → ℕ :=
  fun q => if q.val = i then
      min (fcell ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N))) (wAt I i)
    else x q.castSucc

/-- One fold of dimension `i` (`i < I.N`): dimension `i` gets width `fstep W`, a new last
dimension of width 8 is appended. -/
def applyFold (I : SSInst) (i : ℕ) : SSInst where
  N := I.N + 1
  w := fun r => if h : r.val < I.N then
      (if r.val = i then fstep (I.w ⟨r.val, h⟩) else I.w ⟨r.val, h⟩) else 8
  lab := fun x r =>
    if h : r.val < I.N then
      (if fcell ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N)) = 0 then decide (x r = 1)
        else I.lab (backFold I i x) ⟨r.val, h⟩)
    else fsig ((wAt I i + 1) / 3) (xAt x i) (x (Fin.last I.N))

/-- Number of folds needed to bring width `W` down to `≤ 8`. -/
def nfold (W : ℕ) : ℕ := if h : W ≤ 8 then 0 else nfold (fstep W) + 1
termination_by W
decreasing_by unfold fstep; omega

/-- The fold plan: dimension `0` folded `nfold w₀` times, then dimension `1`, ... -/
def foldPlan (ws : List ℕ) : List ℕ :=
  (List.range ws.length).flatMap (fun i => List.replicate (nfold (ws.getD i 0)) i)

def foldList : SSInst → List ℕ → SSInst
  | I, [] => I
  | I, i :: is => foldList (applyFold I i) is

def unfoldList : (I : SSInst) → (l : List ℕ) → (Fin (foldList I l).N → ℕ) → (Fin I.N → ℕ)
  | _, [], x => x
  | I, i :: is, x => backFold I i (unfoldList (applyFold I i) is x)

/-- Final padding of every dimension to width 8 (copies of the last ray). -/
def padAll (I : SSInst) : SSInst where
  N := I.N
  w := fun _ => 8
  lab := fun x => I.lab (fun q => min (x q) (I.w q))

def foldAll (I : SSInst) : SSInst := padAll (foldList I (foldPlan (List.ofFn I.w)))

def unfoldAll (I : SSInst) : (Fin (foldAll I).N → ℕ) → (Fin I.N → ℕ) :=
  fun x => unfoldList I (foldPlan (List.ofFn I.w))
    (fun q => min (x q) ((foldList I (foldPlan (List.ofFn I.w))).w q))

end ContiguousCake597.Approximate.HD


