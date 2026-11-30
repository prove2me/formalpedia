-- Prove2me | Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
-- name    : PinwheelDensity_ExactRange_CoverCheck
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:29:14.477101+00:00
-- url     : https://prove2.me/theorems/a9b18f09-26ed-5571-91ed-1be264f2e7c6
-- title:
--   Kernel-checkable dominance-box coverage certificates
-- statement:
--   This file sets up exact, natural-number-only certificates showing that every density vector in a region of a *density domain* is pinwheel schedulable. It follows the dominance-box method of Fujiwara, Gutowski, Ouchi and Wolff and the gap test of Lemma C.1 in Arisan's appendix.
--
--   **Bounds and regions.** A bound $b=(p,q,s)$ stands for the rational $p/q$ with a strictness flag $s$. As a lower bound it means $p/q<x$ if $s$ holds and $p/q\le x$ otherwise; as an upper bound it means $x<p/q$ or $x\le p/q$. A *region* is a list of pairs (lower bound, upper bound), one pair per coordinate.
--
--   **Domains.** A domain $\mathcal D=(n,B,\pi)$ consists of the vectors $d=(d_1,\dots,d_n)$ of rationals with $d_1\ge d_2\ge\dots\ge d_n>0$ and
--
--   $$
--   \sum_{i=1}^{n} d_i\le B \quad(\pi=\text{false}),\qquad \sum_{i=1}^{n-1} d_i\le B \quad(\pi=\text{true}).
--   $$
--
--   The first is a *density* domain; the second, where the smallest density is left out, is a *potential* domain. A region $R$ is *covered* for a property $S$ of period lists if every $d\in\mathcal D$ lying in $R$ satisfies $S(1/d_1,\dots,1/d_n)$. The intended property is rational-period schedulability (`RatSchedulable`).
--
--   **Words.** A cyclic word $w$ over the letters $0,1,2,\dots$ defines the schedule $t\mapsto w[t \bmod |w|]$. Letter $i$ is task $i$, and letters that are not tasks are idle days. Words are stored in chunks: a natural number encodes up to 64 letters in base 16 below a leading sentinel digit. For task $i$ with occurrences $t_0<\dots<t_{k-1}$ in $w$, extended periodically by $t_{j+k}=t_j+|w|$, and a bound $b=(p,q,s)$, the check `taskOK` asks that $p,q>0$, $k\ge1$, $|w|\,p\le k\,q$, and
--
--   $$
--   (t_l-t_j-1)\,p<(l-j)\,q\quad\text{(closed $b$)},\qquad (t_l-t_j-1)\,p\le(l-j)\,q\quad\text{(strict $b$)}
--   $$
--
--   for all $0\le j<l<2k$. A linear scan over the doubled word checks this by keeping the running minimum of $p\,t_j+q\,(C-j)$. `wordOK w (b_0,\dots,b_{n-1})` asks this for every task. The word then dominates the box of density vectors with each $d_i$ below its bound $b_i$.
--
--   **Coverage trees.** A coverage tree has four kinds of node. An *empty* leaf is a region that misses the domain. A *box* leaf is a region contained, inside the domain, in the box of a certified word. A *hole* is a region covered by an external result. A *split* cuts coordinate $i$ at a rational $x$. The region test normalizes the bounds using $d_1\ge\dots\ge d_n$ and uses the sum constraint: coordinate $i$ is at most $B$ minus the lower bounds of the other summed coordinates. Words and their boxes are stored in a binary tree `BT` and addressed by bit strings; `btOK` checks every word. `checkTree` validates a coverage tree.
--
--   All checkers are written with recursors and explicit strict evaluation, so the Lean kernel can run them with `decide +kernel`.
--
--   **Formalization Note.** Only definitions are given here. The soundness theorem, that a valid tree over certified words covers its region, is a separate platform theorem.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff, A Simple Computer-Assisted Proof of the 5/6-Bound for Real-Period Pinwheel Scheduling (2026), Sections 3–4 (dominance boxes, density and potential domains); Arisan, mission paper 387, Appendix C, Lemma C.1 (gap test)

import Mathlib

/-!
# Kernel-friendly coverage certificates for pinwheel density domains

All checkers below use natural-number arithmetic only (rationals are numerator/denominator
pairs compared by cross-multiplication), so that they can be evaluated by `decide +kernel`.
The semantic predicates (`Dom.Mem`, `InRegion`, `InBox`) are stated over `ℚ`.
-/

namespace PinwheelDensity.ExactRange.Cover

/-- A rational bound `num/den` with a strictness flag. As a lower bound it means `num/den < x`
(strict) or `num/den ≤ x`; as an upper bound it means `x < num/den` (strict) or `x ≤ num/den`. -/
structure QB where
  num : ℕ
  den : ℕ
  strict : Bool
deriving DecidableEq, Repr

/-- `x` satisfies the lower bound `b`. -/
def QB.Lo (b : QB) (x : ℚ) : Prop :=
  if b.strict then (b.num : ℚ) / b.den < x else (b.num : ℚ) / b.den ≤ x

/-- `x` satisfies the upper bound `b`. -/
def QB.Up (b : QB) (x : ℚ) : Prop :=
  if b.strict then x < (b.num : ℚ) / b.den else x ≤ (b.num : ℚ) / b.den

/-! ### Words

A cyclic word over the letters `0, 1, …` (letter `i` is task `i`; letters that are not tasks are idle
days) is stored as a list of natural-number chunks. A chunk `c` encodes up to 64 letters in base 16,
least significant digit first, terminated by a leading sentinel digit `1`: decoding stops as soon
as the remaining value is below 16. -/

/-- The letters encoded by a chunk (with fuel). -/
def decodeChunk : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c => cond (Nat.blt c 16) [] (c % 16 :: decodeChunk f (c / 16))

/-- The word encoded by a list of chunks. -/
def decodeWord : List ℕ → List ℕ
  | [] => []
  | c :: cs => decodeChunk 64 c ++ decodeWord cs

/-- Positions (offset by `t`) at which the letter `i` occurs in `w`. -/
def occFrom (i : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: w, t => cond (Nat.beq c i) (t :: occFrom i w (t + 1)) (occFrom i w (t + 1))

/-- One step of the gap scan at an occurrence at time `t` with index `k`: with
`h = un·t + ud·(C - k)` and `M` the minimum of the earlier values, require `h ≤ un + M` (if `op`)
or `h < un + M`, i.e. `(t - t_j - 1)·un ≤ (k - j)·ud` (resp. `<`) for every earlier occurrence
`t_j` with index `j`. -/
def gapOK (un ud C : ℕ) (op : Bool) (t k M : ℕ) : Bool :=
  Nat.beq k 0 || cond op (Nat.ble (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k))) (Nat.add un M))
    (Nat.blt (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k))) (Nat.add un M))

/-- The new running minimum after an occurrence at time `t` with index `k`. -/
def gapMin (un ud C : ℕ) (t k M : ℕ) : ℕ :=
  cond (Nat.beq k 0) (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k)))
    (cond (Nat.ble M (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k)))) M
      (Nat.add (Nat.mul un t) (Nat.mul ud (Nat.sub C k))))

/-- Strict evaluation: `frc x k = k x`, but the kernel first reduces `x` to a literal, so that
accumulators do not build up unevaluated terms. -/
def frc {α : Sort _} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (Nat.add n 1)) x

/-- Gap scan through one chunk `c` (with fuel `f`), continuing with `rest` after the chunk.
Returns `0` on failure. State: time `t`, occurrence count `k`, running minimum `M`.
(Written with the recursor, which the kernel evaluates fastest.) -/
def scanC (i un ud C : ℕ) (op : Bool) (rest : ℕ → ℕ → ℕ → ℕ) (f : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ t k M => rest t k M)
    (fun _ ih c t k M =>
      cond (Nat.blt c 16) (rest t k M)
        (frc (Nat.div c 16) fun c' => frc (Nat.add t 1) fun t' =>
          cond (Nat.beq (Nat.mod c 16) i)
            (cond (gapOK un ud C op t k M)
              (frc (Nat.add k 1) fun k' => frc (gapMin un ud C t k M) fun M' => ih c' t' k' M') 0)
            (ih c' t' k M))) f

/-- Gap scan through a list of chunks, continuing with `fin` at the end. -/
def scanL (i un ud C : ℕ) (op : Bool) (fin : ℕ → ℕ → ℕ → ℕ) (cs : List ℕ) :
    ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) fin
    (fun c _ ih => scanC i un ud C op ih 64 c) cs

/-- Gap scan through the doubled word `cs cs`. Returns `0` on failure, and `k + 1` for `k` the
number of occurrences of `i` in the doubled word on success. -/
def scan2 (i un ud C : ℕ) (op : Bool) (cs : List ℕ) : ℕ :=
  scanL i un ud C op (scanL i un ud C op (fun _ k _ => Nat.add k 1) cs) cs 0 0 0

/-- Length of a chunk (with fuel), continuing with `rest`. -/
def lenC (rest : ℕ → ℕ) (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ t => rest t)
    (fun _ ih c t => cond (Nat.blt c 16) (rest t) (ih (Nat.div c 16) (Nat.add t 1))) f

/-- Length of the word encoded by a list of chunks. -/
def wlen (cs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun t => t) (fun c _ ih t => lenC ih 64 c t) cs 0

/-- The cyclic word `cs` of length `N` serves task `i` at every density in the upper bound `b`:
over the doubled word, with `n` the number of occurrences of `i` in the word, `n ≥ 1`,
`N·num ≤ n·den`, and every pair of occurrences passes the gap test. -/
def taskOK (cs : List ℕ) (N i : ℕ) (b : QB) : Bool :=
  Nat.blt 0 b.num && Nat.blt 0 b.den &&
    (Nat.blt 1 (scan2 i b.num b.den (Nat.mul 2 N) b.strict cs) &&
      Nat.ble (Nat.mul (Nat.mul 2 N) b.num)
        (Nat.mul (Nat.sub (scan2 i b.num b.den (Nat.mul 2 N) b.strict cs) 1) b.den))

/-- Check every task `i, i+1, …` against the bounds `bs`. -/
def tasksOK (cs : List ℕ) (N : ℕ) (bs : List QB) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun b _ ih i => taskOK cs N i b && ih (Nat.add i 1)) bs

/-- The cyclic word encoded by `cs` dominates the box `bs = (b_0, …, b_{n-1})` of task densities. -/
def wordOK (cs : List ℕ) (bs : List QB) : Bool :=
  Nat.blt 0 (wlen cs) && tasksOK cs (wlen cs) bs 0

/-- A density vector lies in the box `bs` (upper bounds per task). -/
def InBox (bs : List QB) (d : List ℚ) : Prop :=
  List.Forall₂ (fun b x => QB.Up b x) bs d

/-! ### Domains and regions -/

/-- A density domain of dimension `n`: decreasing positive densities whose sum (if `pot = false`)
or whose sum without the last (smallest) entry (if `pot = true`) is at most `Bn/Bd`. -/
structure Dom where
  n : ℕ
  Bn : ℕ
  Bd : ℕ
  pot : Bool
deriving DecidableEq, Repr

/-- Membership of a density vector in the domain. -/
def Dom.Mem (D : Dom) (d : List ℚ) : Prop :=
  d.length = D.n ∧ d.Pairwise (· ≥ ·) ∧ (∀ x ∈ d, 0 < x) ∧
    (if D.pot then (d.take (D.n - 1)).sum else d.sum) ≤ (D.Bn : ℚ) / D.Bd

/-- A region: per coordinate a lower and an upper bound. -/
abbrev Region := List (QB × QB)

/-- Membership of a density vector in a region. -/
def InRegion (R : Region) (d : List ℚ) : Prop :=
  List.Forall₂ (fun p x => QB.Lo p.1 x ∧ QB.Up p.2 x) R d

/-- The full region `0 < dᵢ ≤ a/b` in dimension `n`. -/
def fullR (n a b : ℕ) : Region := List.replicate n (⟨0, 1, true⟩, ⟨a, b, false⟩)

/-- Every density vector of the domain inside the region gives a schedulable list of periods
`1/dᵢ`. (Schedulability is supplied as a parameter `S` so that this file has no dependency.) -/
def Covered (S : List ℚ → Prop) (D : Dom) (R : Region) : Prop :=
  ∀ d : List ℚ, D.Mem d → InRegion R d → S (d.map fun x => 1 / x)

/-! ### Nat-only rational arithmetic on bounds

All functions evaluated by the kernel are written with recursors and use `frc`-style forcing, so
that intermediate values are computed once. -/

/-- `a < b` for the values `an/ad`, `bn/bd` (positive denominators). -/
def qlt (an ad bn bd : ℕ) : Bool := Nat.blt (Nat.mul an bd) (Nat.mul bn ad)

/-- `a ≤ b`. -/
def qle (an ad bn bd : ℕ) : Bool := Nat.ble (Nat.mul an bd) (Nat.mul bn ad)

/-- The larger of two lower bounds (strict if a larger-or-equal strict one is present). -/
def loMax (a b : QB) : QB :=
  cond (qlt a.num a.den b.num b.den) b
    (cond (qlt b.num b.den a.num a.den) a ⟨a.num, a.den, a.strict || b.strict⟩)

/-- The smaller of two upper bounds. -/
def upMin (a b : QB) : QB :=
  cond (qlt a.num a.den b.num b.den) a
    (cond (qlt b.num b.den a.num a.den) b ⟨a.num, a.den, a.strict || b.strict⟩)

/-- Strict evaluation of a Boolean. -/
def frcB {α : Sort _} (x : Bool) (k : Bool → α) : α :=
  Bool.rec (motive := fun _ => α) (k false) (k true) x

/-- Strict evaluation of a bound. -/
def frcQ {α : Sort _} (b : QB) (k : QB → α) : α :=
  frc b.num fun n => frc b.den fun d => frcB b.strict fun s => k ⟨n, d, s⟩

/-- Strict evaluation of a list of bounds. -/
def frcL {α : Sort _} (l : List QB) (k : List QB → α) : α :=
  List.rec (motive := fun _ => (List QB → α) → α) (fun k => k [])
    (fun a _ ih k => frcQ a fun a' => ih fun t => k (a' :: t)) l k

/-- First components. -/
def fstL (R : Region) : List QB :=
  List.rec (motive := fun _ => List QB) [] (fun p _ ih => p.1 :: ih) R

/-- Second components. -/
def sndL (R : Region) : List QB :=
  List.rec (motive := fun _ => List QB) [] (fun p _ ih => p.2 :: ih) R

/-- Normalized lower bounds: `lo'ᵢ = max(loᵢ, lo'ᵢ₊₁)`, using `dᵢ ≥ dᵢ₊₁`. -/
def normLo (l : List QB) : List QB :=
  List.rec (motive := fun _ => List QB) []
    (fun a _ ih => List.casesOn (motive := fun _ => List QB) ih [a]
      (fun b t => loMax a b :: b :: t)) l

/-- See `normUp`: running minimum starting from `c`. -/
def normUpAux (l : List QB) : QB → List QB :=
  List.rec (motive := fun _ => QB → List QB) (fun _ => [])
    (fun a _ ih c => upMin c a :: ih (upMin c a)) l

/-- Normalized upper bounds: `hi'ᵢ = min(hiᵢ, hi'ᵢ₋₁)`, using `dᵢ ≤ dᵢ₋₁`. -/
def normUp (l : List QB) : List QB :=
  List.casesOn (motive := fun _ => List QB) l [] (fun a t => a :: normUpAux t a)

/-- Sum of the values of a list of bounds, as an unreduced fraction `(num, den)`. -/
def qsumP (l : List QB) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 1)
    (fun a _ ih => (Nat.add (Nat.mul a.num ih.2) (Nat.mul ih.1 a.den), Nat.mul a.den ih.2)) l

/-- Numerator of `qsumP`. -/
def qsumN (l : List QB) : ℕ := (qsumP l).1

/-- See `qsumN`. -/
def qsumD (l : List QB) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => Nat.mul a.den ih) l

/-- Number of strict bounds in a list. -/
def nStrict (l : List QB) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => cond a.strict (Nat.add ih 1) ih) l

/-- The first `k` entries. -/
def takeR {β : Type} (k : ℕ) : List β → List β :=
  Nat.rec (motive := fun _ => List β → List β) (fun _ => [])
    (fun _ ih l => List.casesOn (motive := fun _ => List β) l [] (fun a t => a :: ih t)) k

/-- The `j`-th entry, or `x` if out of range. -/
def nthD {β : Type} (l : List β) (x : β) : ℕ → β :=
  List.rec (motive := fun _ => ℕ → β) (fun _ => x)
    (fun a _ ih j => Nat.casesOn (motive := fun _ => β) j a (fun j' => ih j')) l

/-- The length of a list. -/
def lenR {β : Type} (l : List β) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add ih 1) l

/-- Replace the `j`-th entry by `v`. -/
def setR {β : Type} (l : List β) (v : β) : ℕ → List β :=
  List.rec (motive := fun _ => ℕ → List β) (fun _ => [])
    (fun a t ih j => Nat.casesOn (motive := fun _ => List β) j (v :: t) (fun j' => a :: ih j')) l

/-- The upper bound `hi` certifies the box bound `u`: `hi < u`, or `hi = u` with `hi` strict, or
`hi ≤ u` for a closed `u`. -/
def upFits (hi u : QB) : Bool :=
  cond u.strict
    (qlt hi.num hi.den u.num u.den ||
      (hi.strict && qle hi.num hi.den u.num u.den))
    (qle hi.num hi.den u.num u.den)

/-- The sum bound `B - T + l` (strict when `s`) certifies the box bound `u`. Compares
`B + l` with `u + T` without subtraction. -/
def sumFits (Bn Bd Tn Td : ℕ) (l : QB) (s : Bool) (u : QB) : Bool :=
  cond u.strict
    (qlt (Nat.add (Nat.mul Bn l.den) (Nat.mul l.num Bd)) (Nat.mul Bd l.den)
        (Nat.add (Nat.mul u.num Td) (Nat.mul Tn u.den)) (Nat.mul u.den Td) ||
      (s && qle (Nat.add (Nat.mul Bn l.den) (Nat.mul l.num Bd)) (Nat.mul Bd l.den)
        (Nat.add (Nat.mul u.num Td) (Nat.mul Tn u.den)) (Nat.mul u.den Td)))
    (qle (Nat.add (Nat.mul Bn l.den) (Nat.mul l.num Bd)) (Nat.mul Bd l.den)
        (Nat.add (Nat.mul u.num Td) (Nat.mul Tn u.den)) (Nat.mul u.den Td))

/-- All denominators in the region are positive. -/
def regionOK (R : Region) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => Nat.blt 0 p.1.den && Nat.blt 0 p.2.den && ih) R

/-- Index of the sum-bounded coordinate used for coordinate `i`: `i` itself, or the last summed
coordinate `n - 2` for the unsummed last coordinate of a potential domain. -/
def starIdx (D : Dom) (i : ℕ) : ℕ :=
  cond D.pot (cond (Nat.ble i (Nat.sub D.n 2)) i (Nat.sub D.n 2)) i

/-- The summed part of a list of lower bounds (all but the last entry for potential domains). -/
def summed (D : Dom) (lo : List QB) : List QB :=
  cond D.pot (takeR (Nat.sub D.n 1) lo) lo

/-- Some coordinate has an empty interval `[lo, hi]`. -/
def crossed (lo hi : List QB) : Bool :=
  List.rec (motive := fun _ => List QB → Bool) (fun _ => false)
    (fun a _ ih hs => List.casesOn (motive := fun _ => Bool) hs false
      (fun b bs => qlt b.num b.den a.num a.den ||
        ((a.strict || b.strict) && qle b.num b.den a.num a.den) || ih bs)) lo hi

/-- Basic well-formedness of a region for the domain. -/
def regionWF (D : Dom) (R : Region) : Bool :=
  regionOK R && Nat.beq (lenR R) D.n && Nat.blt 0 D.Bd

/-- The region (intersected with the domain) is empty, given forced normalized bounds. -/
def emptyCore (D : Dom) (lo hi : List QB) (Tn Td ns : ℕ) : Bool :=
  qlt D.Bn D.Bd Tn Td || (Nat.blt 0 ns && qle D.Bn D.Bd Tn Td) || crossed lo hi

/-- The region (intersected with the domain) is empty. -/
def emptyTest (D : Dom) (R : Region) : Bool :=
  regionWF D R &&
    frcL (normLo (fstL R)) fun lo => frcL (normUp (sndL R)) fun hi =>
      frc (qsumN (summed D lo)) fun Tn => frc (qsumD (summed D lo)) fun Td =>
        frc (nStrict (summed D lo)) fun ns => emptyCore D lo hi Tn Td ns

/-- Check the coordinates `i, i+1, …` of the box: either the normalized upper bound or the sum
bound certifies the box bound. -/
def boxFits (D : Dom) (lo : List QB) (nS Tn Td ns : ℕ) (hi : List QB) :
    List QB → ℕ → Bool :=
  List.rec (motive := fun _ => List QB → ℕ → Bool)
    (fun us _ => List.casesOn (motive := fun _ => Bool) us true (fun _ _ => false))
    (fun h _ ih us i => List.casesOn (motive := fun _ => Bool) us false
      (fun u us' =>
        (upFits h u ||
          (Nat.blt (starIdx D i) nS &&
            sumFits D.Bn D.Bd Tn Td (nthD lo ⟨0, 1, false⟩ (starIdx D i))
              (Nat.blt 0 (Nat.sub ns (cond (nthD lo ⟨0, 1, false⟩ (starIdx D i)).strict 1 0))) u)) &&
          ih us' (Nat.add i 1))) hi

/-- Every point of the region (intersected with the domain) lies in the box `bx`. -/
def leafOK (D : Dom) (R : Region) (bx : List QB) : Bool :=
  regionWF D R &&
    frcL (normLo (fstL R)) fun lo => frcL (normUp (sndL R)) fun hi =>
      frc (qsumN (summed D lo)) fun Tn => frc (qsumD (summed D lo)) fun Td =>
        frc (nStrict (summed D lo)) fun ns =>
          frc (lenR (summed D lo)) fun nS => boxFits D lo nS Tn Td ns hi bx 0

/-- A binary tree of certificate entries: each leaf holds a word (chunk encoding) and its box. -/
inductive BT where
  | leaf (w : List ℕ) (b : List QB) : BT
  | node (l r : BT) : BT
deriving Repr

/-- The box at the address `k` (binary digits, least significant first, select the branch). -/
noncomputable def btGet (t : BT) (k : ℕ) : List QB :=
  BT.rec (motive := fun _ => ℕ → List QB) (fun _ b _ => b)
    (fun _ _ ihl ihr k => cond (Nat.beq (Nat.mod k 2) 0) (ihl (Nat.div k 2)) (ihr (Nat.div k 2))) t k

/-- Every word of the tree dominates its box. -/
noncomputable def btOK (t : BT) : Bool :=
  BT.rec (motive := fun _ => Bool) (fun w b => wordOK w b) (fun _ _ ihl ihr => ihl && ihr) t

/-- A coverage tree: an empty leaf, a leaf covered by the box at address `k`, a hole (covered by an
external theorem for exactly that region), or a split of coordinate `i` at `xn/xd` (left `dᵢ < x`
if `ls`, else `dᵢ ≤ x`; right the complement). -/
inductive CTree where
  | empty : CTree
  | box (k : ℕ) : CTree
  | hole (k : ℕ) : CTree
  | split (i xn xd : ℕ) (ls : Bool) (l r : CTree) : CTree
deriving Repr

/-- `holes[k] = R`. -/
def holeOK (holes : List Region) (k : ℕ) (R : Region) : Bool :=
  decide (holes[k]? = some R)

/-- Validity of a coverage tree for a region, with boxes from the certificate tree `bt`. -/
noncomputable def checkTree (D : Dom) (bt : BT) (holes : List Region) (T : CTree) :
    Region → Bool :=
  CTree.rec (motive := fun _ => Region → Bool)
    (fun R => emptyTest D R)
    (fun k R => leafOK D R (btGet bt k))
    (fun k R => holeOK holes k R)
    (fun i xn xd ls _ _ ihl ihr R =>
      Nat.blt i (lenR R) && Nat.blt 0 xd &&
        ihl (setR R ((nthD R (⟨0, 1, false⟩, ⟨0, 1, false⟩) i).1, ⟨xn, xd, ls⟩) i) &&
        ihr (setR R (⟨xn, xd, !ls⟩, (nthD R (⟨0, 1, false⟩, ⟨0, 1, false⟩) i).2) i)) T

end PinwheelDensity.ExactRange.Cover


