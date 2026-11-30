-- Prove2me | Definitions.hex_56.hex_7c.Def_RSCCap_Defs
-- name    : RSCCap_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:23:20.515098+00:00
-- url     : https://prove2.me/theorems/567c9b22-73c3-57a0-8ba6-9cf4bc9a3b8d
-- title:
--   Uniform Reed–Solomon capacity list decoder: table fields and list-level algorithm
-- statement:
--   This definition file contains the data structures and the list-level decoding algorithm of a **uniform capacity list decoder for Reed–Solomon codes** over arbitrary finite fields presented by operation tables.
--
--   1. **Table fields.** Field elements are natural-number labels. A table field $T=(q,z,o,\mathrm{add},\mathrm{mul},\mathrm{neg},\mathrm{inv})$ stores the size $q$, the labels $z,o$ of $0,1$ and the four operation tables, in the format of the public field presentation (entry $a\cdot q+b$ of the addition table is the label of $a+b$). The operations `fadd`, `fmul`, `fneg`, `finv`, sums, products, powers, integer and binomial coefficients are computed by table look-up.
--   2. **Fuel.** Every potentially large enumeration runs over `rng pad s`, the numbers below both $s$ and the length of a unary *fuel* list `pad`; the decoder `dec (w, pad)` returns a flag `false` when the fuel was insufficient for the enumeration it needed.
--   3. **Parsing.** `udec` reads the unary-coded input $w$ (the field tables, $k$, $n$, $A$, the evaluation points and the received word) as a list of numbers.
--   4. **Algebraic path.** For parameters $(d,W,C)$ found by a fuel-guarded search (`tuples`, `good`: multiplicity $m=d^3$, $Y$-degree budget $B=\lceil mA/(k-1)\rceil$, and the strict counting condition $n\cdot|\text{keys}|<|\text{monomials}|$), the decoder builds the linear system of the local contact constraints (`mons`, `keysOf`, `entry`, `rows`), solves it by Gaussian elimination (`gauss`, `kernelVec`) to get an interpolating polynomial $Q(X,Y_0,\dots,Y_d)$, builds the quadratic extension $\mathbb F_{q^2}$ as a second table field (`findQuad`, `extTF`; the swap `eSw` makes base labels $a<q$ stand for $a+0\cdot\theta$), and enumerates all roots $f$ of the differential equation $Q(X,f,f^{[1]},\dots,f^{[d]})=0$ of degree $<k$ by Hensel-type lifting from base points (`liftC`, `candLarge`).
--   5. **Fallback and pruning.** Without good parameters the decoder enumerates all $q^k$ coefficient vectors when the fuel allows (`candBF`). The candidates are finally filtered by agreement $\ge A$ and deduplicated (`prune`), and the list is written in the output format (`encOutU`).
--
--   The definitions are used by theorems stating that `dec` is polynomial-time in the sense of the Boolean-stack machine framework, and that, once it reports success, its output is the exact list of codewords of degree $<k$ agreeing with the received word in at least $A$ positions.
-- source:
--   Submission #495 (Reed–Solomon codes at capacity), Theorem 1.1 p.2 and Algorithm of Sections 3–5; ref/paper.txt

import Mathlib

namespace RSC

def rng (pad : List Unit) (s : ℕ) : List ℕ :=
  (List.range pad.length).filter (fun i => decide (i < s))

def npow (pad : List Unit) (b t : ℕ) : ℕ := (rng pad t).foldl (fun acc _ => acc * b) 1

def dfac (pad : List Unit) (u s : ℕ) : ℕ := (rng pad s).foldl (fun acc t => acc * (u - t)) 1

def fac (pad : List Unit) (s : ℕ) : ℕ := (rng pad s).foldl (fun acc t => acc * (t + 1)) 1

def nchs (pad : List Unit) (u s : ℕ) : ℕ := dfac pad u s / fac pad s

def digs (b t i : ℕ) (pad : List Unit) : List ℕ :=
  (rng pad t).map (fun j => i / npow pad b j % b)

def bvecs (pad : List Unit) (b t : ℕ) : List (List ℕ) :=
  (rng pad (npow pad b t)).map (fun i => digs b t i pad)

def leq (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => decide (p.1 ≠ p.2))).isEmpty

def lsum (l : List ℕ) : ℕ := l.foldl (· + ·) 0

def wsum (l : List ℕ) (w : ℕ → ℕ) : ℕ :=
  lsum ((l.zip (List.range l.length)).map (fun p => p.1 * w p.2))

abbrev TF := ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ

def tq (T : TF) : ℕ := T.1
def tz (T : TF) : ℕ := T.2.1
def to1 (T : TF) : ℕ := T.2.2.1
def fadd (T : TF) (a b : ℕ) : ℕ := T.2.2.2.1[a * T.1 + b]?.getD 0
def fmul (T : TF) (a b : ℕ) : ℕ := T.2.2.2.2.1[a * T.1 + b]?.getD 0
def fneg (T : TF) (a : ℕ) : ℕ := T.2.2.2.2.2.1[a]?.getD 0
def finv (T : TF) (a : ℕ) : ℕ := T.2.2.2.2.2.2[a]?.getD 0
def fsub (T : TF) (a b : ℕ) : ℕ := fadd T a (fneg T b)
def fsum (T : TF) (xs : List ℕ) : ℕ := xs.foldl (fadd T) (tz T)
def fprod (T : TF) (xs : List ℕ) : ℕ := xs.foldl (fmul T) (to1 T)
def fpow (pad : List Unit) (T : TF) (a e : ℕ) : ℕ := (rng pad e).foldl (fun acc _ => fmul T acc a) (to1 T)

def fnat (T : TF) (n : ℕ) : ℕ :=
  (Nat.bits n).reverse.foldl
    (fun acc b => if b then fadd T (fadd T acc acc) (to1 T) else fadd T acc acc) (tz T)

def fint (T : TF) (z : ℤ) : ℕ := if z < 0 then fneg T (fnat T z.natAbs) else fnat T z.natAbs

def fchs (pad : List Unit) (T : TF) (u s : ℕ) : ℕ := fnat T (nchs pad u s)

def udStep (st : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  if b then (st.1 + 1, st.2) else (0, st.2 ++ [st.1])

def udec (w : List Bool) : List ℕ := (w.foldl udStep (0, [])).2

def encU (a : ℕ) : List Bool := List.replicate a true ++ [false]

def encOutU (L : List (List ℕ)) : List Bool := encU L.length ++ L.flatMap (fun c => c.flatMap encU)

def pq (ns : List ℕ) : ℕ := ns[0]?.getD 0

def ptab (ns : List ℕ) : TF :=
  (pq ns, ns[1]?.getD 0, ns[2]?.getD 0,
    (ns.drop 3).take (pq ns * pq ns),
    (ns.drop (3 + pq ns * pq ns)).take (pq ns * pq ns),
    (ns.drop (3 + 2 * (pq ns * pq ns))).take (pq ns),
    (ns.drop (3 + 2 * (pq ns * pq ns) + pq ns)).take (pq ns))

def poff (ns : List ℕ) : ℕ := 3 + 2 * (pq ns * pq ns) + 2 * pq ns

def pk (ns : List ℕ) : ℕ := ns[poff ns]?.getD 0
def pn (ns : List ℕ) : ℕ := ns[poff ns + 1]?.getD 0
def pA (ns : List ℕ) : ℕ := ns[poff ns + 2]?.getD 0
def pα (ns : List ℕ) : List ℕ := (ns.drop (poff ns + 3)).take (pn ns)
def py (ns : List ℕ) : List ℕ := (ns.drop (poff ns + 3 + pn ns)).take (pn ns)

def evalP (T : TF) (c : List ℕ) (x : ℕ) : ℕ := c.reverse.foldl (fun acc a => fadd T (fmul T acc x) a) (tz T)

def agreeCount (T : TF) (c αs ys : List ℕ) : ℕ :=
  ((αs.zip ys).filter (fun p => decide (evalP T c p.1 = p.2))).length

def keep (T : TF) (A : ℕ) (αs ys : List ℕ) (c : List ℕ) : Bool := decide (A ≤ agreeCount T c αs ys)

def memL (L : List (List ℕ)) (c : List ℕ) : Bool := !(L.filter (fun x => leq x c)).isEmpty

def dedupStep (acc : List (List ℕ)) (c : List ℕ) : List (List ℕ) :=
  if memL acc c then acc else acc ++ [c]

def dedupL (L : List (List ℕ)) : List (List ℕ) := L.foldl dedupStep []

def candBF (pad : List Unit) (q k : ℕ) : List (List ℕ) := bvecs pad q k

def prune (T : TF) (A : ℕ) (αs ys : List ℕ) (cands : List (List ℕ)) : List (List ℕ) :=
  dedupL (cands.filter (keep T A αs ys))

def mOf (d : ℕ) : ℕ := d ^ 3

def Bof (d k A : ℕ) : ℕ := (mOf d * A + (k - 1) - 1) / (k - 1)

def eligible (m A K B W C : ℕ) (u : List ℕ) : Bool :=
  decide (u.tail[1]?.getD 0 ≤ m) &&
  decide (wsum u.tail (fun _ => 1) ≤ B) &&
  decide (u.head?.getD 0 + (K - 1) * wsum u.tail (fun _ => 1) < m * A) &&
  decide (wsum u.tail (fun j => j - 1) ≤ W) &&
  decide (wsum u.tail (fun j => if 2 ≤ j then 1 else 0) ≤ C)

def mons (pad : List Unit) (d k A W C : ℕ) : List (List ℕ) :=
  ((rng pad (mOf d * A)).flatMap (fun x =>
      (bvecs pad (Bof d k A + 1) (d + 1)).map (fun ys => x :: ys))).filter
    (eligible (mOf d) A k (Bof d k A) W C)

def keysOf (pad : List Unit) (d m W : ℕ) : List (List ℕ) :=
  (bvecs pad (W + 2 * m + 1) (d + 2)).filter (fun l =>
    decide (l[0]?.getD 0 + d * l[1]?.getD 0 < m) &&
    decide (l[2]?.getD 0 ≤ 2 * m - 1) &&
    decide (lsum (((l.drop 2).zip (List.range d)).map (fun p => p.1 * p.2)) ≤ W + m - 1))

def rwExp (d t : ℕ) (s : List ℕ) : List ℕ :=
  [t + lsum (s.map (fun x => x - 1)), (s.filter (fun x => decide (x = 0))).length] ++
    (List.range d).map (fun j => (s.filter (fun x => decide (x = j + 1))).length)

def rwSign (s : List ℕ) : ℤ := (-1) ^ lsum (s.map (fun x => x - 1))

def tabVal (pad : List Unit) (d t c : ℕ) (e : List ℕ) : ℤ :=
  (((bvecs pad (d + 1) c).filter (fun s => leq (rwExp d t s) e)).map rwSign).sum

def entry (pad : List Unit) (T : TF) (d m : ℕ) (α y : ℕ) (e u : List ℕ) : ℕ :=
  if (((u.drop 2).zip (e.drop 2)).filter (fun p => decide (p.2 < p.1))).isEmpty then
    fsum T ((rng pad m).flatMap (fun t => (rng pad (t + 1)).map (fun c =>
      fmul T (fmul T (fmul T (fchs pad T (u[1]?.getD 0) c) (fpow pad T y (u[1]?.getD 0 - c)))
                (fmul T (fchs pad T (u[0]?.getD 0) (t - c)) (fpow pad T α (u[0]?.getD 0 - (t - c)))))
        (fint T (tabVal pad d t c
          (e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)))))))
  else tz T

def rows (pad : List Unit) (T : TF) (d m : ℕ) (αs ys : List ℕ) (ks ms : List (List ℕ)) :
    List (List ℕ) :=
  (αs.zip ys).flatMap (fun p => ks.map (fun e => ms.map (fun u => entry pad T d m p.1 p.2 e u)))

def axpy (T : TF) (a : ℕ) (x y : List ℕ) : List ℕ := (y.zip x).map (fun p => fsub T p.1 (fmul T a p.2))

def reduceRow (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) : List ℕ :=
  piv.foldl (fun r pr => axpy T (r[pr.1]?.getD (tz T)) pr.2 r) r

def scaleV (T : TF) (a : ℕ) (x : List ℕ) : List ℕ := x.map (fun b => fmul T a b)

def gaussStep (T : TF) (piv : List (ℕ × List ℕ)) (r : List ℕ) : List (ℕ × List ℕ) :=
  let r' := reduceRow T piv r
  let p := r'.findIdx (fun a => decide (a ≠ tz T))
  if p < r'.length then
    let r'' := scaleV T (finv T (r'[p]?.getD (tz T))) r'
    (piv.map (fun pr => (pr.1, axpy T (pr.2[p]?.getD (tz T)) r'' pr.2))) ++ [(p, r'')]
  else piv

def gauss (T : TF) (M : List (List ℕ)) : List (ℕ × List ℕ) := M.foldl (gaussStep T) []

def kernelVec (T : TF) (ncols : ℕ) (piv : List (ℕ × List ℕ)) : List ℕ :=
  let c := (List.range ncols).findIdx (fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty)
  (List.range ncols).map (fun j =>
    if j = c then to1 T
    else fneg T (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[c]?.getD (tz T)))

def noRoot (pad : List Unit) (T : TF) (s t : ℕ) : Bool :=
  ((rng pad (tq T)).filter (fun x => decide (fmul T x x = fadd T (fmul T s x) t))).isEmpty

def findQuad (pad : List Unit) (T : TF) : ℕ × ℕ :=
  (((rng pad (tq T)).flatMap (fun s => (rng pad (tq T)).map (fun t => (s, t)))).filter
    (fun p => noRoot pad T p.1 p.2)).head?.getD (0, 0)

def eSw (T : TF) (b : ℕ) : ℕ := if b = 0 then tz T else if b = tz T then 0 else b

def eAdd (T : TF) (x y : ℕ) : ℕ :=
  fadd T (x % tq T) (y % tq T) + tq T * eSw T (fadd T (eSw T (x / tq T)) (eSw T (y / tq T)))

def eMul (T : TF) (st : ℕ × ℕ) (x y : ℕ) : ℕ :=
  fadd T (fmul T (x % tq T) (y % tq T)) (fmul T (fmul T (eSw T (x / tq T)) (eSw T (y / tq T))) st.2) +
    tq T * eSw T (fadd T (fadd T (fmul T (x % tq T) (eSw T (y / tq T)))
      (fmul T (eSw T (x / tq T)) (y % tq T)))
      (fmul T (fmul T (eSw T (x / tq T)) (eSw T (y / tq T))) st.1))

def eNeg (T : TF) (x : ℕ) : ℕ := fneg T (x % tq T) + tq T * eSw T (fneg T (eSw T (x / tq T)))

def eInv (pad : List Unit) (T : TF) (st : ℕ × ℕ) (x : ℕ) : ℕ :=
  ((rng pad (tq T * tq T)).filter (fun y => decide (eMul T st x y = to1 T))).head?.getD (tz T)

def extTF (pad : List Unit) (T : TF) : TF :=
  let st := findQuad pad T
  let Q := tq T * tq T
  (Q, tz T, to1 T,
    (rng pad Q).flatMap (fun x => (rng pad Q).map (fun y => eAdd T x y)),
    (rng pad Q).flatMap (fun x => (rng pad Q).map (fun y => eMul T st x y)),
    (rng pad Q).map (fun x => eNeg T x),
    (rng pad Q).map (fun x => eInv pad T st x))

def derivE (pad : List Unit) (T : TF) (e : List ℕ) (G : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  G.map (fun t => (t.1.head?.getD 0 :: (t.1.tail.zip e).map (fun p => p.1 - p.2),
    fmul T t.2 (fprod T ((t.1.tail.zip e).map (fun p => fnat T (dfac pad p.1 p.2))))))

def unitV (d j : ℕ) : List ℕ := (List.range (d + 1)).map (fun l => if l = j then 1 else 0)

def evalAt (pad : List Unit) (T : TF) (G : List (List ℕ × ℕ)) (x : ℕ) (zs : List ℕ) : ℕ :=
  fsum T (G.map (fun t => fmul T t.2 (fmul T (fpow pad T x (t.1.head?.getD 0))
    (fprod T ((t.1.tail.zip zs).map (fun p => fpow pad T p.2 p.1))))))

def tmul (pad : List Unit) (T : TF) (L : ℕ) (a b : List ℕ) : List ℕ :=
  (rng pad L).map (fun s => fsum T ((rng pad (s + 1)).map (fun r =>
    fmul T (a[r]?.getD (tz T)) (b[s - r]?.getD (tz T)))))

def tone (pad : List Unit) (T : TF) (L : ℕ) : List ℕ :=
  (rng pad L).map (fun s => if s = 0 then to1 T else tz T)

def tpow (pad : List Unit) (T : TF) (L : ℕ) (a : List ℕ) (e : ℕ) : List ℕ :=
  (rng pad e).foldl (fun acc _ => tmul pad T L acc a) (tone pad T L)

def thasse (pad : List Unit) (T : TF) (L l : ℕ) (f : List ℕ) : List ℕ :=
  (rng pad L).map (fun s => fmul T (fchs pad T (s + l) l) (f[s + l]?.getD (tz T)))

def tshift (pad : List Unit) (T : TF) (L α u : ℕ) : List ℕ :=
  (rng pad L).map (fun s => fmul T (fchs pad T u s) (fpow pad T α (u - s)))

def tadd (T : TF) (a b : List ℕ) : List ℕ := (a.zip b).map (fun p => fadd T p.1 p.2)

def evalTrunc (pad : List Unit) (T : TF) (d L α : ℕ) (f : List ℕ) (G : List (List ℕ × ℕ)) :
    List ℕ :=
  G.foldl (fun acc t => tadd T acc
      ((((rng pad (d + 1)).zip t.1.tail).foldl
          (fun pr p => tmul pad T L pr (tpow pad T L (thasse pad T L p.1 f) p.2))
          (tshift pad T L α (t.1.head?.getD 0))).map (fun a => fmul T t.2 a)))
    ((rng pad L).map (fun _ => tz T))

def liftC (pad : List Unit) (T : TF) (d K : ℕ) (G : List (List ℕ × ℕ)) (j α : ℕ) (β : List ℕ) :
    List ℕ :=
  let b := evalAt pad T (derivE pad T (unitV d j) G) α β
  let f := ((rng pad K).filter (fun i => decide (j < i))).foldl (fun f i =>
      f ++ [fmul T (fneg T ((evalTrunc pad T d (i - j + 1) α f G)[i - j]?.getD (tz T)))
        (finv T (fmul T b (fchs pad T i j)))]) (β.take (j + 1))
  (rng pad K).map (fun s => fsum T ((rng pad K).map (fun i =>
    fmul T (fmul T (f[i]?.getD (tz T)) (fchs pad T i s)) (fpow pad T (fneg T α) (i - s)))))

def candLarge (pad : List Unit) (T : TF) (d K B D : ℕ) (Q : List (List ℕ × ℕ)) : List (List ℕ) :=
  (bvecs pad (B + 1) (d + 1)).flatMap (fun e =>
    (rng pad (d + 1)).flatMap (fun j =>
      (rng pad D).flatMap (fun a =>
        (bvecs pad (tq T) (d + 1)).map (fun β =>
          liftC pad T d K (derivE pad T e Q) j a β))))

def tuples (pad : List Unit) : List (ℕ × ℕ × ℕ) :=
  (rng pad pad.length).flatMap (fun d =>
    (rng pad (2 * d ^ 4 + 1)).flatMap (fun W =>
      (rng pad (2 * d ^ 3 + 1)).map (fun C => (d, W, C))))

def fits (pad : List Unit) (q k n A : ℕ) (τ : ℕ × ℕ × ℕ) : Bool :=
  let d := τ.1
  let m := mOf d
  let B := Bof d k A
  decide (npow pad (τ.2.1 + 2 * m + 1) (d + 2) ≤ pad.length) &&
  decide (npow pad (B + 1) (d + 1) ≤ pad.length) &&
  decide (m * A + B + d + k + n + 2 ≤ pad.length) &&
  decide (npow pad (d + 1) m ≤ pad.length) &&
  decide (q * q * q * q + 1 ≤ pad.length) &&
  decide (npow pad (q * q) (d + 1) ≤ pad.length)

def good (pad : List Unit) (q k n A : ℕ) (τ : ℕ × ℕ × ℕ) : Bool :=
  decide (2 ≤ τ.1) && decide (2 ≤ k) && fits pad q k n A τ &&
  decide (Bof τ.1 k A < k) && decide (mOf τ.1 * A < q * q) &&
  decide (n * (keysOf pad τ.1 (mOf τ.1) τ.2.1).length < (mons pad τ.1 k A τ.2.1 τ.2.2).length)

def interpQ (pad : List Unit) (T : TF) (k A : ℕ) (αs ys : List ℕ) (τ : ℕ × ℕ × ℕ) :
    List (List ℕ × ℕ) :=
  let d := τ.1
  let ms := mons pad d k A τ.2.1 τ.2.2
  ms.zip (kernelVec T ms.length (gauss T (rows pad T d (mOf d) αs ys (keysOf pad d (mOf d) τ.2.1) ms)))

def algCands (pad : List Unit) (T : TF) (k A : ℕ) (αs ys : List ℕ) (τ : ℕ × ℕ × ℕ) :
    List (List ℕ) :=
  ((candLarge pad (extTF pad T) τ.1 k (Bof τ.1 k A) (mOf τ.1 * A)
      (interpQ pad T k A αs ys τ)).filter
    (fun c => (c.filter (fun a => decide (tq T ≤ a))).isEmpty))

def dec (x : List Bool × List Unit) : Bool × List Bool :=
  let ns := udec x.1
  let pad := x.2
  let T := ptab ns
  let q := pq ns
  let k := pk ns
  let n := pn ns
  let A := pA ns
  let αs := pα ns
  let ys := py ns
  if n < A then (true, encOutU [])
  else
    let gs := (tuples pad).filter (good pad q k n A)
    if gs.isEmpty then
      if npow pad q k + k ≤ pad.length then (true, encOutU (prune T A αs ys (candBF pad q k)))
      else (false, [])
    else (true, encOutU (prune T A αs ys (algCands pad T k A αs ys (gs.head?.getD (0, 0, 0)))))

end RSC


