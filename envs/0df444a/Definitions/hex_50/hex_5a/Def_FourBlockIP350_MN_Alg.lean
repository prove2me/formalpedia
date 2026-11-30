-- Prove2me | Definitions.hex_50.hex_5a.Def_FourBlockIP350_MN_Alg
-- name    : FourBlockIP350_MN_Alg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:16.599071+00:00
-- url     : https://prove2.me/theorems/505a53fc-75d4-574d-8959-67129c6a1fc4
-- title:
--   Explicit list-level 4-block algorithm (Sections 3-5 and Theorem 1.1)
-- statement:
--   The explicit algorithm behind the main theorem (Theorem 1.1) of the 4-block paper, written as list-level functions in the binary polynomial-time calculus.
--
--   An instance of 4-block integer programming is encoded as a record $D=(k,n,\text{rows},b,c,\ell,u)$, where $k$ is the block dimension, $n$ the number of bricks, and $\ell,u$ are possibly infinite lower and upper bounds. On top of this encoding the definition provides:
--
--   1. the bound $\Gamma(D)$ on the size of an optimal solution and the truncated instance $\mathrm{trunc}(D,\Gamma)$, in which every infinite bound is replaced by $\pm\Gamma$, together with the recession instance $\mathrm{rec}(D,\Gamma)$ used to detect unboundedness;
--   2. the penalized value function of Section 3: for a global vector $x$ it calls the value/witness oracle for the generalized $n$-fold program on the local variables and adds the distance penalty $\sum_j \operatorname{dist}(t_j,[0,R_j])$, scaled by a period $M$;
--   3. the residue enumeration of Theorem 5.2: for every residue class $q$ of the global variables modulo the period $M$ it calls a discrete convic minimizer on a Euclidean ball, and keeps the best candidate;
--   4. the two-call finite-bounds solver $\mathrm{mainL}$ that runs the procedure above on the truncated and the recession instance and assembles the answer (optimal solution, infeasible, or unbounded).
--
--   All functions read a unary padding word whose length is a computable function of $k$ and the largest local entry $\bar\Delta$. The padding pays for the parameter-dependent part of the running time, so the remaining cost is polynomial in the input length.
--
--   **Formalization Note** The value/witness oracle and the convic minimizer are arguments (`VW` and `CM`) of these functions, so this definition contains no axioms about them. Their specifications are in `FourBlockIP350_MN_Spec`.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, Sections 3-5 and proof of Theorem 1.1 (pp. 6-16)

import Mathlib
import Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
import Definitions.hex_7c.hex_f5.Def_FourBlockIP350_Main_IDPPeriod
import Definitions.hex_21.hex_b7.Def_FourBlockIP350_Main_Penalty
namespace FourBlockIP350.MN
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
abbrev Data4 := ℕ × ℕ × List (List ℤ) × List ℤ × List ℤ × List (Bool × ℤ) × List (Bool × ℤ)
def Data4.k (D : Data4) : ℕ := D.1
def Data4.n (D : Data4) : ℕ := D.2.1
def Data4.rows (D : Data4) : List (List ℤ) := D.2.2.1
def Data4.b (D : Data4) : List ℤ := D.2.2.2.1
def Data4.c (D : Data4) : List ℤ := D.2.2.2.2.1
def Data4.lo (D : Data4) : List (Bool × ℤ) := D.2.2.2.2.2.1
def Data4.hi (D : Data4) : List (Bool × ℤ) := D.2.2.2.2.2.2
def epOf : Option ℤ → Bool × ℤ
  | none => (false, 0)
  | some a => (true, a)
def data4 {k n : ℕ} (I : FourBlock k n) : Data4 :=
  (k, n, (blockOrder k n).map (fun r => (blockOrder k n).map (fun j => I.program.matrix r j)),
    (blockOrder k n).map I.b, (blockOrder k n).map I.c,
    (blockOrder k n).map (fun j => epOf (I.lower j)),
    (blockOrder k n).map (fun j => epOf (I.upper j)))
def maxLoc {k n : ℕ} (I : FourBlock k n) : ℕ := maxEntry I.localPart
def powFold (b m : ℕ) : ℕ := (List.range m).foldl (fun acc _ => acc * b) 1
def sumAbsN (a : List ℤ) : ℕ := (sumAbs a).toNat
def maxNat (a : List ℕ) : ℕ := a.foldl max 0
def maxLocL (D : Data4) : ℕ := maxNat (D.rows.map fun row => maxNat ((row.drop D.k).map Int.natAbs))
def tLoL (Γ : ℤ) (l u : Bool × ℤ) : ℤ := if l.1 then l.2 else if u.1 then u.2 - Γ else -Γ
def tHiL (Γ : ℤ) (l u : Bool × ℤ) : ℤ := if u.1 then u.2 else if l.1 then l.2 + Γ else Γ
def gamL (D : Data4) : ℕ :=
  let m := D.b.length + D.c.length + 1
  let Hs := sumAbsN (D.rows.flatMap id)
  let Ls := sumAbsN (D.lo.map Prod.snd) + sumAbsN (D.hi.map Prod.snd)
  let β := 1 + Hs + sumAbsN D.b + (Hs + 1) * Ls
  powFold (2 * m * β + 1) m
def truncL (D : Data4) (Γ : ℤ) : Data4 :=
  (D.k, D.n, D.rows, D.b, D.c,
    (D.lo.zip D.hi).map (fun p => (true, tLoL Γ p.1 p.2)),
    (D.lo.zip D.hi).map (fun p => (true, tHiL Γ p.1 p.2)))
def recL (D : Data4) (Γ : ℤ) : Data4 :=
  (D.k, D.n, D.rows, D.b.map (fun _ => 0), D.c,
    (D.lo.zip D.hi).map (fun p => (true, if p.1.1 then 0 else -Γ)),
    (D.lo.zip D.hi).map (fun p => (true, if p.2.1 then 0 else Γ)))
def rngL (e : ℕ) (p : List Unit) : List ℕ := (List.range p.length).filter (fun i => decide (i < e))
def powL (x : ℕ × ℕ × List Unit) : ℕ := (rngL x.2.1 x.2.2).foldl (fun acc _ => acc * x.1) 1
def lcmL (x : ℕ × List Unit) : ℕ :=
  (rngL x.1 x.2).foldl (fun acc i => acc * (i + 1) / Nat.gcd acc (i + 1)) 1
def perL (k Δ : ℕ) (p : List Unit) : ℕ :=
  (powL (2 * (4 * k + 1) * powL (2 * (k + k) * Δ + 1, k + k, p) + 1, k, p) *
      lcmL (powL (2 * (4 * k + 1) * powL (2 * (k + k) * Δ + 1, k + k, p) + 1, k, p), p)) *
    ((powL (2 * (4 * k + 1) * Δ + 1, k, p) * lcmL (powL (2 * (4 * k + 1) * Δ + 1, k, p), p)) * 1)
def idpcKap (a b : ℕ) : ℕ := 32 * ((a + b + 2) * (a + b + 2) * (a + b + 2) * (a + b + 2))
abbrev VW := Data4 × List ℤ × List Unit → ℤ × List ℤ
abbrev Ctx := Data4 × List ℤ × ℕ × List ℤ × List Unit
abbrev CM := Ctx × List Unit → List ℤ
def Ctx.D (c : Ctx) : Data4 := c.1
def Ctx.xs (c : Ctx) : List ℤ := c.2.1
def Ctx.M (c : Ctx) : ℕ := c.2.2.1
def Ctx.R (c : Ctx) : List ℤ := c.2.2.2.1
def Ctx.pad (c : Ctx) : List Unit := c.2.2.2.2
def dCtx (c : Ctx) : ℕ := c.D.k
def rhoCtx (c : Ctx) : ℕ := max 1 (c.D.k * maxNat (c.R.map Int.toNat))
def tL (D : Data4) (X : ℕ) : ℕ :=
  let S := sumAbsN (D.rows.flatMap id)
  let L := sumAbsN (D.lo.map Prod.snd) + sumAbsN (D.hi.map Prod.snd)
  let cS := sumAbsN D.c
  cS * (X + L) + (cS * L + 1) * (sumAbsN D.b + S * (X + L))
def distL (t R : ℤ) : ℤ := max 0 (max (-t) (t - R))
def jtL (vw : VW) (x : Ctx × List ℤ) : ℤ :=
  let c := x.1
  let w := x.2
  let X := sumAbsN c.xs + c.M * rhoCtx c
  (vw (c.D, vadd c.xs (smulL c.M w), c.pad)).1 +
    (2 * (tL c.D X : ℤ) + 1) * ((w.zip c.R).map fun p => distL p.1 p.2).sum
def digitsQ (M k i : ℕ) : List ℕ × ℕ :=
  (List.range k).foldl (fun acc _ => (acc.1 ++ [acc.2 % M], acc.2 / M)) ([], i)
def resCand (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) (M : ℕ) (q : List ℤ) :
    Bool × ℤ × List ℤ × List ℤ :=
  let loG := (D.lo.take D.k).map Prod.snd
  let hiG := (D.hi.take D.k).map Prod.snd
  let al : List ℤ := (loG.zip q).map fun p : ℤ × ℤ => -((-(p.1 - p.2)) / (M : ℤ))
  let be : List ℤ := (hiG.zip q).map fun p : ℤ × ℤ => (p.1 - p.2) / (M : ℤ)
  if ((al.zip be).filter fun p : ℤ × ℤ => decide (p.2 < p.1)).isEmpty then
    let R := vsub be al
    let xs := vadd q (smulL M al)
    let w := cmin ((D, xs, M, R, pad), pad)
    let x := vadd q (smulL M (vadd al w))
    let r := vw (D, x, pad)
    (true, r.1, x, r.2)
  else (false, 0, [], [])
def bestCand (cs : List (Bool × ℤ × List ℤ × List ℤ)) : Bool × ℤ × List ℤ × List ℤ :=
  cs.foldl (fun acc c => if c.1 && (!acc.1 || decide (c.2.1 < acc.2.1)) then c else acc)
    (false, 0, [], [])
def boxNonemptyE (D : Data4) : Bool :=
  ((D.lo.zip D.hi).filter fun p => decide (p.2.2 < p.1.2)).isEmpty
def fbL (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) : Bool × List ℤ × ℤ :=
  if boxNonemptyE D then
    let M := D.k * perL (3 * D.k) (maxLocL D + 1) pad
    let idx := (List.range pad.length).filter fun i => decide ((digitsQ M D.k i).2 = 0)
    let cands := idx.map fun i =>
      resCand vw cmin D pad M ((digitsQ M D.k i).1.map fun d => (d : ℤ))
    let best := bestCand cands
    let z := best.2.2.1 ++ best.2.2.2
    if best.1 && decide (mvL D.rows z = D.b) then (true, z, best.2.1) else (false, [], 0)
  else (false, [], 0)
def mainL (vw : VW) (cmin : CM) (D : Data4) (pad : List Unit) : List Bool :=
  let G : ℤ := gamL D
  let r1 := fbL vw cmin (truncL D G) pad
  if r1.1 then
    let r2 := fbL vw cmin (recL D G) pad
    if decide (r2.2.2 < 0) then [false, true]
    else [true] ++ encList encInt r1.2.1 ++ encInt r1.2.2
  else [false, false]
def mainAlgWith (parse : List Bool → Data4) (vw : VW) (cmin : CM)
    (x : List Bool × List Unit) : List Bool :=
  mainL vw cmin (parse x.1) x.2
def vwNeed (k Δ : ℕ) : ℕ := dpNeed (9 * k) (Δ + 1) (graverBound (9 * k) (Δ + 1))
def convNeed (d : ℕ) : ℕ := 2 ^ (2 ^ (4 * d + 16))
def fbNeed (k Δ : ℕ) : ℕ :=
  2 ^ idpcKap (3 * k) Δ + (k * idpPeriod (3 * k) Δ) ^ k + vwNeed k Δ + convNeed k
def idpBits (K Δ : ℕ) : ℕ :=
  let U := (2 * (K + K) * Δ + 1) ^ (K + K)
  let K1 := (2 * (4 * K + 1) * U + 1) ^ K
  let K2 := (2 * (4 * K + 1) * Δ + 1) ^ K
  K1 * (K1 + 1) + K2 * (K2 + 1) + 1
def kapM (k Δ : ℕ) : ℕ :=
  idpcKap (3 * k) (Δ + 1) + k * (Nat.size k + idpBits (3 * k) (Δ + 1)) +
    Nat.size (vwNeed k (Δ + 1)) + 2 ^ (4 * k + 16) + 3
end FourBlockIP350.MN


