-- Prove2me | Definitions.hex_72.hex_60.Def_FourBlockIP350_VW_Alg
-- name    : FourBlockIP350_VW_Alg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:10:34.189325+00:00
-- url     : https://prove2.me/theorems/72606730-a7a0-54aa-8f22-47aca798c782
-- title:
--   Value-and-witness oracle for the penalized value function (code)
-- statement:
--   Executable list-level code for the value-and-witness oracle of Lemma 3.2 (program (3.3)).
--
--   The input is the raw data of a 4-block instance $I$ together with a global vector $x\in\mathbb Z^k$: dimensions $k,n$, the flattened dense constraint matrix, $b$, $c$, the box bounds, and $x$. The front end `buildVW` builds the data of the generalized $n$-fold program (3.3). It has $n+1$ bricks with blocks of size $3k$.
--
--   1. Brick $i<n$ has global block $[B_i\ 0\ 0]$ and local block $[D_i\ I\ -I]$, with variables $y^{(i)}$ and slacks $s^{(i)}_\pm$.
--   2. The last brick, $[I\ -I\ 0]$, carries the global slacks.
--   3. The boxes are $[\ell,u]$ for $y$, $[0,S(x)]$ for the slacks, and $0$ for the padding.
--   4. The costs are $c_y$, then the penalty coefficient $K$ on the slacks, then $0$.
--   5. The right-hand side is $b-Zx$.
--
--   The program also returns the constant $c_0^\top x$. The output writer `outVW` encodes $c_0^\top x+\mathrm{opt}$ followed by the $y$-part of the optimal point. `vwAlgWith` runs the $n$-fold solver `solveL` on the built program.
--
--   **Formalization Note** Namespace `FourBlockIP350.VW`. Dimensions are capped by input lengths so that the code runs in polynomial time on all inputs.
-- source:
--   Lemma 3.2 and program (3.3) of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), pp. 7-8

import Mathlib
import Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
import Definitions.hex_21.hex_b7.Def_FourBlockIP350_Main_Penalty
namespace FourBlockIP350.VW
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
abbrev FBData := ℕ × ℕ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ
def fbData {k n : ℕ} (I : FourBlock k n) (x : ZVec k) : FBData :=
  (k, n,
    (blockOrder k n).flatMap (fun r => (blockOrder k n).map fun j => I.program.matrix r j),
    (blockOrder k n).map I.b, (blockOrder k n).map I.c,
    (blockOrder k n).map (lo I), (blockOrder k n).map (hi I),
    (List.finRange k).map x)
section build
variable (d : FBData)
def kc : ℕ := min d.1 d.2.2.2.2.2.2.2.length
def ncap : ℕ := min d.2.1 d.2.2.2.1.length
def dimN : ℕ := kc d + ncap d * kc d
def Mget (r c : ℕ) : ℤ := d.2.2.1.getD (r * dimN d + c) 0
def bget (r : ℕ) : ℤ := d.2.2.2.1.getD r 0
def cget (r : ℕ) : ℤ := d.2.2.2.2.1.getD r 0
def loget (r : ℕ) : ℤ := d.2.2.2.2.2.1.getD r 0
def higet (r : ℕ) : ℤ := d.2.2.2.2.2.2.1.getD r 0
def xget (r : ℕ) : ℤ := d.2.2.2.2.2.2.2.getD r 0
def zxL (r : ℕ) : ℤ := ((List.range (kc d)).map fun b => Mget d r b * xget d b).sum
def elL (r : ℕ) : ℤ :=
  ((List.range (ncap d * kc d)).map fun c => Mget d r (kc d + c) * loget d (kc d + c)).sum
def eaL (r : ℕ) : ℤ :=
  ((List.range (ncap d * kc d)).map fun c =>
    |Mget d r (kc d + c)| * (higet d (kc d + c) - loget d (kc d + c))).sum
def rhsL (r : ℕ) : ℤ := bget d r - zxL d r
def sL (r : ℕ) : ℤ := |rhsL d r - elL d r| + eaL d r
def penL : ℤ :=
  ((List.range (dimN d)).map fun c => |cget d c| * (higet d c - loget d c)).sum + 1
def c0L : ℤ := ((List.range (kc d)).map fun b => cget d b * xget d b).sum
def vwB (i : ℕ) : List (List ℤ) :=
  (List.range (3 * kc d)).map fun a => (List.range (3 * kc d)).map fun b =>
    if i < ncap d then
      (if a < kc d ∧ b < kc d then Mget d a (kc d + i * kc d + b) else 0)
    else
      (if a < kc d then (if b = a then 1 else if b = kc d + a then -1 else 0) else 0)
def vwD (i : ℕ) : List (List ℤ) :=
  (List.range (3 * kc d)).map fun a => (List.range (3 * kc d)).map fun b =>
    if i < ncap d ∧ a < kc d then
      (if b < kc d then Mget d (kc d + i * kc d + a) (kc d + i * kc d + b)
       else if b = kc d + a then 1 else if b = 2 * kc d + a then -1 else 0)
    else 0
def vwb : List ℤ :=
  (List.range (3 * kc d)).map (fun a => if a < kc d then rhsL d a else 0) ++
  (List.range (ncap d + 1)).flatMap fun i => (List.range (3 * kc d)).map fun a =>
    if i < ncap d ∧ a < kc d then rhsL d (kc d + i * kc d + a) else 0
def vwc : List ℤ :=
  (List.range (ncap d + 1)).flatMap fun i => (List.range (3 * kc d)).map fun b =>
    if i < ncap d then (if b < kc d then cget d (kc d + i * kc d + b) else penL d)
    else (if b < 2 * kc d then penL d else 0)
def vwlo : List ℤ :=
  (List.range (ncap d + 1)).flatMap fun i => (List.range (3 * kc d)).map fun b =>
    if i < ncap d ∧ b < kc d then loget d (kc d + i * kc d + b) else 0
def vwhi : List ℤ :=
  (List.range (ncap d + 1)).flatMap fun i => (List.range (3 * kc d)).map fun b =>
    if i < ncap d then
      (if b < kc d then higet d (kc d + i * kc d + b) else sL d (kc d + i * kc d + b % kc d))
    else (if b < 2 * kc d then sL d (b % kc d) else 0)
def vwInst : Inst :=
  (3 * kc d, ncap d + 1, (List.range (ncap d + 1)).map (vwB d), (List.range (ncap d + 1)).map (vwD d),
    vwb d, vwc d, vwlo d, vwhi d)
def buildVW : ℕ × ℕ × Inst × ℤ := (kc d, ncap d, vwInst d, c0L d)
end build
def yPartL (k n : ℕ) (z : List ℤ) : List ℤ :=
  (List.range (min n z.length)).flatMap fun i => (z.drop (i * (3 * k))).take k
def outVW (k n : ℕ) (c0 : ℤ) (r : Bool × List ℤ × ℤ) : List Bool :=
  encInt (c0 + r.2.2) ++ encList encInt (yPartL k n r.2.1)
def vwAlgWith (parse : List Bool → FBData) (bs : BS) (w : List Bool × List Unit) : List Bool :=
  let d := buildVW (parse w.1)
  outVW d.1 d.2.1 d.2.2.2 (solveL bs d.2.2.1 w.2)
end FourBlockIP350.VW


