-- Prove2me | Definitions.hex_43.hex_2f.Def_FourBlockIP350_VW_Spec
-- name    : FourBlockIP350_VW_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:08.961731+00:00
-- url     : https://prove2.me/theorems/432f8bbc-ca56-4a43-9fda-f0ea0b42c280
-- title:
--   Program (3.3) as a bounded generalized $n$-fold instance
-- statement:
--   Program (3.3) of Lemma 3.2 written as an explicit bounded generalized $n$-fold integer program.
--
--   Let $I$ be a 4-block instance with global variables $x\in\mathbb Z^k$, local variables $y$ (in $n$ bricks of size $k$), and constraints $Zx+Ey=b$. Fix $x$. The definitions are:
--
--   1. $c_0^\top x=\sum_j c_{(\mathrm{global},j)}x_j$, the cost of the global part;
--   2. $\mathrm{rhs}(x)=b-Zx$, the right-hand side seen by the local variables;
--   3. $S(x)_r$, a bound on the residual $|(b-Zx-Ey)_r|$ of row $r$ over the local box;
--   4. `vwBlocks I`, the generalized $n$-fold matrix with $n+1$ bricks of block size $3k$: brick $i<n$ has global block $[B_i\ 0\ 0]$ and local block $[D_i\ I\ -I]$, and the last brick has $[I\ -I\ 0]$ over $0$;
--   5. `vwQ I x`, the bounded program on these blocks with boxes $[\ell,u]$ for $y$, $[0,S(x)]$ for the slacks and $\{0\}$ for padding, costs $(c_y,K\mathbf 1,0)$ with $K$ the penalty coefficient, and right-hand side $\mathrm{rhs}(x)$;
--   6. `yOf`, the map extracting the $y$-part of a point of (3.3).
--
--   The optimal value of (3.3) plus $c_0^\top x$ equals the penalized value function $F(x)$ of Section 3.
-- source:
--   Lemma 3.2 and program (3.3) of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), pp. 7-8

import Mathlib
import Definitions.hex_72.hex_60.Def_FourBlockIP350_VW_Alg
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
namespace FourBlockIP350.VW
open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
section fin
variable {k n : ℕ}
def c0x (I : FourBlock k n) (x : ZVec k) : ℤ := ∑ j, I.c (none, j) * x j
def rhsF (I : FourBlock k n) (x : ZVec k) : BlockRow k n → ℤ := I.b - I.Z.mulVec x
def slackF (I : FourBlock k n) (x : ZVec k) (r : BlockRow k n) : ℤ :=
  |rhsF I x r - ∑ j : LocalCol k n, I.localPart.matrix r j * lo I (some j.1, j.2)| +
    ∑ j : LocalCol k n, |I.localPart.matrix r j| * (hi I (some j.1, j.2) - lo I (some j.1, j.2))
def vwBlocks (I : FourBlock k n) : NFold (3 * k) (n + 1) where
  B i a b :=
    if h : i.val < n then
      (if ha : a.val < k then (if hb : b.val < k then I.localPart.B ⟨i.val, h⟩ ⟨a.val, ha⟩ ⟨b.val, hb⟩
        else 0) else 0)
    else
      (if a.val < k then (if b.val = a.val then 1 else if b.val = k + a.val then -1 else 0) else 0)
  D i a b :=
    if h : i.val < n then
      (if ha : a.val < k then
        (if hb : b.val < k then I.localPart.D ⟨i.val, h⟩ ⟨a.val, ha⟩ ⟨b.val, hb⟩
         else if b.val = k + a.val then 1 else if b.val = 2 * k + a.val then -1 else 0)
       else 0)
    else 0
def vwQ (I : FourBlock k n) (x : ZVec k) : BoundedNFold (3 * k) (n + 1) where
  blocks := vwBlocks I
  b r :=
    if ha : r.2.val < k then
      (match r.1 with
       | none => rhsF I x (none, ⟨r.2.val, ha⟩)
       | some i => if h : i.val < n then rhsF I x (some ⟨i.val, h⟩, ⟨r.2.val, ha⟩) else 0)
    else 0
  c j :=
    if h : j.1.val < n then
      (if hb : j.2.val < k then I.c (some ⟨j.1.val, h⟩, ⟨j.2.val, hb⟩) else penaltyCoefficient I)
    else (if j.2.val < 2 * k then penaltyCoefficient I else 0)
  lower j :=
    if h : j.1.val < n then
      (if hb : j.2.val < k then lo I (some ⟨j.1.val, h⟩, ⟨j.2.val, hb⟩) else 0)
    else 0
  upper j :=
    if h : j.1.val < n then
      (if hb : j.2.val < k then hi I (some ⟨j.1.val, h⟩, ⟨j.2.val, hb⟩)
       else slackF I x (some ⟨j.1.val, h⟩,
         ⟨j.2.val % k, Nat.mod_lt _ (by have := j.2.isLt; omega)⟩))
    else
      (if j.2.val < 2 * k then
        slackF I x (none, ⟨j.2.val % k, Nat.mod_lt _ (by have := j.2.isLt; omega)⟩)
       else 0)
def yOf (z : LocalCol (3 * k) (n + 1) → ℤ) : LocalCol k n → ℤ :=
  fun j => z (⟨j.1.val, by have := j.1.isLt; omega⟩, ⟨j.2.val, by have := j.2.isLt; omega⟩)
end fin
end FourBlockIP350.VW


