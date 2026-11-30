-- Prove2me | Definitions.hex_8f.hex_e8.Def_CB_71
-- name    : CB_71
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:35.579045+00:00
-- url     : https://prove2.me/theorems/8fe84663-3f13-52e6-b952-2d8f3490ac0f
-- title:
--   Coordinating Boundaries library, part 71
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Defs` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_26`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_f5.hex_33.Def_CB_26

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
abbrev St := ℕ × ℕ × LSched
def ext (L : LInst) (st : St) (j : ℕ) : Option St :=
  if max st.2.1 (job L j).2.1 + (job L j).1 ≤ (job L j).2.2 then
    some (st.1, max st.2.1 (job L j).2.1 + (job L j).1,
      st.2.2 ++ [(j, st.1, max st.2.1 (job L j).2.1)])
  else if st.1 + 1 < L.1 ∧ (job L j).2.1 + (job L j).1 ≤ (job L j).2.2 then
    some (st.1 + 1, (job L j).2.1 + (job L j).1, st.2.2 ++ [(j, st.1 + 1, (job L j).2.1)])
  else none
def okSt (L : LInst) (st : St) : Bool :=
  feasB L st.2.2 && decide (st.1 < L.1) && decide (st.2.1 ≤ capOf L)
def keyLt (a b : St) : Bool := decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2.1 < b.2.1))
def pickB (best cand : Option St) : Option St :=
  cand.elim best (fun c => best.elim (some c) (fun b => if keyLt c b then some c else some b))
def colr (K : ℕ) (col : List ℕ) (j : ℕ) : ℕ := min (col.getD j 0) K
def candAt (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S j : ℕ) : Option St :=
  if colr K col j < K ∧ S.testBit (colr K col j) = true then
    ((tab.getD (S ^^^ 2 ^ colr K col j) none).bind (fun st => ext L st j)).filter (okSt L)
  else none
def valAt (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S : ℕ) : Option St :=
  if S = 0 then (if 0 < L.1 then some (0, 0, []) else none)
  else (List.range L.2.length).foldl (fun best j => pickB best (candAt L K col tab S j)) none
def tabF (L : LInst) (K : ℕ) (col : List ℕ) (N : ℕ) : List (Option St) :=
  (List.range N).foldl (fun tab S => tab ++ [valAt L K col tab S]) []
def schOf (o : Option St) : LSched := o.elim [] (fun st => st.2.2)
def solveRep (L : LInst) (K : ℕ) (col : List ℕ) (N : ℕ) : LSched :=
  (tabF L K col N).foldl (fun acc o => better L acc (schOf o)) []
def kk (k fuel : ℕ) : ℕ := min (Nat.size fuel) k
def reps (q K fuel : ℕ) : ℕ := min fuel (2 * q * 3 ^ K)
def draws (r n fuel : ℕ) : ℕ := min fuel (r * n)
def bits (T fuel : ℕ) : ℕ := min fuel (fuel / (T + 1))
def masks (K fuel : ℕ) : ℕ := min (2 * fuel + 1) (2 ^ K)
def wtC (K : ℕ) : List ℕ → List ℕ := fun _ => List.replicate (max K 1) 1
def colsOf (hist : List ℕ) (n ℓ : ℕ) : List ℕ := (hist.drop (ℓ * n)).take n
def ccAlg (x : ℕ × ℕ × ℕ × LInst × List Bool) : LSched :=
  clean x.2.2.2.1 ((List.range (reps x.1 (kk x.2.1 x.2.2.1) x.2.2.1)).foldl
    (fun acc ℓ => better x.2.2.2.1 acc (solveRep x.2.2.2.1 (kk x.2.1 x.2.2.1)
      (colsOf (runSeq (wtC (kk x.2.1 x.2.2.1))
        (bits (draws (reps x.1 (kk x.2.1 x.2.2.1) x.2.2.1) x.2.2.2.1.2.length x.2.2.1) x.2.2.1)
        (draws (reps x.1 (kk x.2.1 x.2.2.1) x.2.2.1) x.2.2.2.1.2.length x.2.2.1) [] x.2.2.2.2)
        x.2.2.2.1.2.length ℓ) (masks (kk x.2.1 x.2.2.1) x.2.2.1))) [])
end CoordBoundaries.Throughput.CC
end


