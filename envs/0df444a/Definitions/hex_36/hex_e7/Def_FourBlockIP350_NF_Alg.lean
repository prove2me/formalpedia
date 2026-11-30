-- Prove2me | Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
-- name    : FourBlockIP350_NF_Alg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:33:40.417749+00:00
-- url     : https://prove2.me/theorems/36e7e4dc-b9ff-5430-985f-2eba8a92f5e0
-- title:
--   Graver-best augmentation solver for generalized hmBcfold IPs (code)
-- statement:
--   Executable list-level code of the Graver-best augmentation solver for bounded generalized $n$-fold integer programs, the algorithm behind Theorem 2.8 (generalized $n$-fold optimization).
--
--   An instance with $n$ bricks of $K\times K$ blocks is stored as raw data: block size $K$, number of bricks $n$, the flattened blocks $B_i, D_i$, the right-hand side $b$, the cost vector $c$ and the box bounds $\ell\le z\le u$. The code consists of:
--
--   1. the instance data `instData` of a `BoundedNFold`, and the conversion `vecOf` of a vector to a list;
--   2. one augmentation round `augRound`: for each step length $\lambda=2^j$ it calls a best-step oracle returning a step $g$ with $\|g\|_1\le G$, $Eg=0$ and $z+\lambda g$ in the box minimizing $c^\top g$, and moves to the best $z+\lambda g$;
--   3. the augmentation loop `augLoop`, iterated $2nK(G+1)(\lfloor\log_2 W\rfloor+2)$ times with $W=\sum_j|c_j|(u_j-\ell_j)$;
--   4. phase 1 `auxInst`/`auxStart`: an auxiliary slack program with $n+1$ bricks of block size $3K$ whose optimum is $0$ iff the original program is feasible, and the projection `projL` back to the original variables;
--   5. the two-phase solver `solveL` and the output encoder `encAnsL`;
--   6. the padding parameter `kap K Δ`, the bit length of the dynamic-programming table bound `dpNeed`.
--
--   **Formalization Note** The code is written over lists of integers so that its polynomial running time can be certified with the `Automatic.Poly` calculus; namespace `FourBlockIP350.NF`.
-- source:
--   Eisenbrand–Hunkenschröder–Klein (arXiv:1802.06289), Graver-best augmentation; Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5

import Mathlib
import Definitions.hex_00.hex_49.Def_FourBlockIP350_NF_GraverBounds
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding
namespace FourBlockIP350.NF
open FourBlockIP350.Main
open scoped BigOperators
abbrev Inst := ℕ × ℕ × List (List (List ℤ)) × List (List (List ℤ)) × List ℤ × List ℤ × List ℤ × List ℤ
def Inst.K (I : Inst) : ℕ := I.1
def Inst.n (I : Inst) : ℕ := I.2.1
def Inst.Bs (I : Inst) : List (List (List ℤ)) := I.2.2.1
def Inst.Ds (I : Inst) : List (List (List ℤ)) := I.2.2.2.1
def Inst.b (I : Inst) : List ℤ := I.2.2.2.2.1
def Inst.c (I : Inst) : List ℤ := I.2.2.2.2.2.1
def Inst.lo (I : Inst) : List ℤ := I.2.2.2.2.2.2.1
def Inst.hi (I : Inst) : List ℤ := I.2.2.2.2.2.2.2
def Inst.Kc (I : Inst) : ℕ := min I.K I.b.length
def Inst.nc (I : Inst) : ℕ := min I.n I.Bs.length
def matL {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) : List (List ℤ) :=
  (List.finRange K).map fun r => (List.finRange K).map fun c => M r c
def vecOf {K n : ℕ} (z : LocalCol K n → ℤ) : List ℤ := (localOrder K n).map z
def funOf (K n : ℕ) (v : List ℤ) : LocalCol K n → ℤ := fun j => v.getD (j.1.val * K + j.2.val) 0
def instData {K n : ℕ} (Q : BoundedNFold K n) : Inst :=
  (K, n, (List.finRange n).map (fun i => matL (Q.blocks.B i)),
    (List.finRange n).map (fun i => matL (Q.blocks.D i)),
    (blockOrder K n).map Q.b, vecOf Q.c, vecOf Q.lower, vecOf Q.upper)
def maxEntry {K n : ℕ} (Q : NFold K n) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin K × Fin K =>
    max (Q.B p.1 p.2.1 p.2.2).natAbs (Q.D p.1 p.2.1 p.2.2).natAbs
def inBox {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) : Prop :=
  ∀ j, Q.lower j ≤ z j ∧ z j ≤ Q.upper j
def dpNeed (K Δ G : ℕ) : ℕ := (2 * (Δ + 1) * (G + 1) + 1) ^ (K + 2)
def kap (k Δ : ℕ) : ℕ := Nat.size (dpNeed (3 * k) (Δ + 1) (graverBound (3 * k) (Δ + 1)))
def vadd (a b : List ℤ) : List ℤ := (a.zip b).map fun p => p.1 + p.2
def vsub (a b : List ℤ) : List ℤ := (a.zip b).map fun p => p.1 - p.2
def smulL (t : ℤ) (a : List ℤ) : List ℤ := a.map fun x => t * x
def dotL (a b : List ℤ) : ℤ := ((a.zip b).map fun p => p.1 * p.2).sum
def mvL (M : List (List ℤ)) (v : List ℤ) : List ℤ := M.map fun row => dotL row v
def zerosL (m : ℕ) : List ℤ := List.replicate m 0
def sumAbs (a : List ℤ) : ℤ := (a.map fun x => |x|).sum
def boxOK (lo hi z : List ℤ) : Bool :=
  decide (z.length = lo.length) && decide (hi.length = lo.length) &&
    ((lo.zip (hi.zip z)).filter fun p => !(decide (p.1 ≤ p.2.2) && decide (p.2.2 ≤ p.2.1))).isEmpty
def boxNonempty (lo hi : List ℤ) : Bool :=
  ((lo.zip hi).filter fun p => decide (p.2 < p.1)).isEmpty
def blk (K : ℕ) (v : List ℤ) (i : ℕ) : List ℤ := (v.drop (i * K)).take K
def maxEntryL (I : Inst) : ℕ :=
  (((I.Bs ++ I.Ds).flatMap id).flatMap id).foldl (fun m x => max m x.natAbs) 0
def rangeMax (lo hi : List ℤ) : ℕ :=
  ((lo.zip hi).map fun p => (p.2 - p.1).toNat).foldl max 0
def wL (I : Inst) : ℕ :=
  ((I.c.zip (I.lo.zip I.hi)).map fun p : ℤ × ℤ × ℤ => |p.1| * (p.2.2 - p.2.1)).sum.toNat
def powsL (R : ℕ) : List ℤ := (List.range (Nat.size R + 1)).map fun j => (2 : ℤ) ^ j
def itersL (N G W : ℕ) (pad : List Unit) : List Unit :=
  (List.range (2 * N)).flatMap fun _ =>
    (pad.take (G + 1)).flatMap fun _ => List.replicate (Nat.size W + 1) ()
abbrev BS := Inst × List ℤ × ℤ × ℕ × List Unit → ℤ × List ℤ
def bestOf (tries : List (ℤ × (ℤ × List ℤ))) : ℤ × (ℤ × List ℤ) :=
  tries.foldl (fun acc t => if t.1 * t.2.1 < acc.1 * acc.2.1 then t else acc) (0, (0, []))
def augRound (bs : BS) (I : Inst) (G : ℕ) (pad : List Unit) (pows : List ℤ) (z : List ℤ) :
    List ℤ :=
  let best := bestOf (pows.map fun lam => (lam, bs (I, z, lam, G, pad)))
  let z' := vadd z (smulL best.1 best.2.2)
  if decide (best.1 * best.2.1 < 0) && boxOK I.lo I.hi z' then z' else z
def augLoop (bs : BS) (I : Inst) (G : ℕ) (pad : List Unit) (pows : List ℤ)
    (iters : List Unit) (z0 : List ℤ) : List ℤ :=
  iters.foldl (fun z _ => augRound bs I G pad pows z) z0
def unitRow (K r : ℕ) (s : ℤ) : List ℤ := (List.range K).map fun c => if c = r then s else 0
def zeroRows (K m : ℕ) : List (List ℤ) := List.replicate m (zerosL (3 * K))
def auxB (K : ℕ) (Bi : List (List ℤ)) : List (List ℤ) :=
  (List.range K).map (fun r => Bi.getD r [] ++ zerosL (2 * K)) ++ zeroRows K (2 * K)
def auxD (K : ℕ) (Di : List (List ℤ)) : List (List ℤ) :=
  (List.range K).map (fun r => Di.getD r [] ++ unitRow K r 1 ++ unitRow K r (-1)) ++
    zeroRows K (2 * K)
def auxBn (K : ℕ) : List (List ℤ) :=
  (List.range K).map (fun r => zerosL K ++ unitRow K r 1 ++ unitRow K r (-1)) ++ zeroRows K (2 * K)
def slackBound (I : Inst) : ℤ :=
  sumAbs I.b + sumAbs (((I.Bs ++ I.Ds).flatMap id).flatMap id) * (sumAbs I.lo + sumAbs I.hi)
def auxInst (I : Inst) : Inst :=
  let K := I.Kc
  let n := I.nc
  let S := slackBound I
  (3 * K, n + 1,
    (List.range n).map (fun i => auxB K (I.Bs.getD i [])) ++ [auxBn K],
    (List.range n).map (fun i => auxD K (I.Ds.getD i [])) ++ [zeroRows K (3 * K)],
    (I.b.take K ++ zerosL (2 * K)) ++
      (List.range n).flatMap (fun i => (I.b.drop (K + i * K)).take K ++ zerosL (2 * K)) ++
      zerosL (3 * K),
    (List.range n).flatMap (fun _ => zerosL K ++ List.replicate (2 * K) 1) ++
      (zerosL K ++ List.replicate (2 * K) 1),
    (List.range n).flatMap (fun i => blk K I.lo i ++ zerosL (2 * K)) ++ zerosL (3 * K),
    (List.range n).flatMap (fun i => blk K I.hi i ++ List.replicate (2 * K) S) ++
      (zerosL K ++ List.replicate (2 * K) S))
def res0 (I : Inst) : List ℤ :=
  let K := I.Kc
  vsub (I.b.take K)
    ((List.range I.nc).foldl (fun acc i => vadd acc (mvL (I.Bs.getD i []) (blk K I.lo i)))
      (zerosL K))
def resI (I : Inst) (i : ℕ) : List ℤ :=
  let K := I.Kc
  vsub ((I.b.drop (K + i * K)).take K) (mvL (I.Ds.getD i []) (blk K I.lo i))
def posL (r : List ℤ) : List ℤ := r.map fun x => max x 0
def negL (r : List ℤ) : List ℤ := r.map fun x => max (-x) 0
def auxStart (I : Inst) : List ℤ :=
  (List.range I.nc).flatMap (fun i => blk I.Kc I.lo i ++ posL (resI I i) ++ negL (resI I i)) ++
    (zerosL I.Kc ++ posL (res0 I) ++ negL (res0 I))
def projL (K n : ℕ) (za : List ℤ) : List ℤ :=
  (List.range n).flatMap fun i => (za.drop (i * (3 * K))).take K
def gOf (I : Inst) : ℕ := graverBound (3 * I.Kc) (maxEntryL I + 1)
def solveL (bs : BS) (I : Inst) (pad : List Unit) : Bool × List ℤ × ℤ :=
  if boxNonempty I.lo I.hi then
    let G := gOf I
    let A := auxInst I
    let za := augLoop bs A G pad (powsL (rangeMax A.lo A.hi))
      (itersL (3 * I.Kc * (I.nc + 1)) G (wL A) pad) (auxStart I)
    if dotL A.c za = 0 then
      let z := augLoop bs I G pad (powsL (rangeMax I.lo I.hi))
        (itersL (I.Kc * I.nc) G (wL I) pad) (projL I.Kc I.nc za)
      (true, z, dotL I.c z)
    else (false, [], 0)
  else (false, [], 0)
def encAnsL (r : Bool × List ℤ × ℤ) : List Bool :=
  if r.1 then [true] ++ encList encInt r.2.1 ++ encInt r.2.2 else [false, false]
def nfoldAlgWith (parse : List Bool → Inst) (bs : BS) (x : List Bool × List Unit) : List Bool :=
  encAnsL (solveL bs (parse x.1) x.2)
end FourBlockIP350.NF


