-- Prove2me | Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding
-- name    : IdentifyControl_RawEncoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:52:14.7644+00:00
-- url     : https://prove2.me/theorems/a3a896a2-ee5f-5ff7-8649-48828de6aed6
-- title:
--   Raw encodings of the reductions of Theorems C.1, C.2 and C.4
-- statement:
--   **Raw encodings** of the four reduction steps of Appendix C (Theorems C.1, C.2 and C.4): the same constructions as in the typed definitions `IdentifyControl_PathInterdiction`, `IdentifyControl_ThreeCopies`, `IdentifyControl_Subdivide` and `IdentifyControl_SwitchGadget`, written on numbers and lists of numbers so that they can be computed by a Turing machine.
--
--   1. A **raw formula** is a triple $(n, m, (C_1, \dots, C_\ell))$, each term $C_j$ a list of raw literals $(\beta, i, b)$: the variable is $y_i$ if $\beta$ is true and $x_i$ otherwise, and $b$ is its sign. The raw form of a DNF formula $\varphi$ is $\mathrm{dataQ}(\varphi)$.
--   2. A **raw instance** is a tuple $r = (N, A, s, t, F, B)$: $N$ nodes $0, \dots, N-1$, a list $A$ of arcs given by (tail, head), terminals $s, t$, a list $F$ of forbidden pairs given by positions in $A$, and one prescribed-arc flag per arc in $B$.
--   3. $r$ **represents** a typed instance $(D, s, t, \mathcal F, \bar E)$ along an injective node numbering $\iota : V \to \{0, \dots, N - 1\}$ and a list $(e_0, \dots, e_{m-1})$ listing every arc of $D$ exactly once when
--   $$
--   A = \bigl((\iota(\mathrm{tail}\, e_j), \iota(\mathrm{head}\, e_j))\bigr)_{j<m},\quad s = \iota(s_D),\quad t = \iota(t_D),\quad F = \text{the positions of the pairs},\quad B = (\mathbb 1[e_j \in \bar E])_{j<m}.
--   $$
--   4. The stages are `rawpre` (the preprocessing $\psi = (\varphi \wedge \neg y_a \wedge \neg y_b) \vee (x_a \wedge y_a) \vee (x_b \wedge y_b)$ of Theorem C.1), `s1` (the Forbidden Pairs Path Interdiction instance of Theorem C.1), `st2` (the three copies of Theorem C.2), `s3` (subdivision of every arc into $2|\mathcal F|+1$ pieces) and `s4` (the switch gadgets of Theorem C.4). `s1`, `s3` and `s4` label nodes and arcs by short lists of numbers and number them by their positions (`asm`). `pipeline` is the composite `s4 ∘ s3 ∘ st2 ∘ s1 ∘ rawpre`.
--   5. `mkC r k` is the instance $(D, s, t, \bar E, k)$ of Theorem C.4 coded by $r$: nodes $0, \dots, N$, the arcs of $A$, terminals $s, t$, and $\bar E$ the arcs flagged in $B$.
--
--   These encodings connect the typed correctness proofs of the reductions with their polynomial-time computability: the raw pipeline is computable in polynomial time, and it represents the typed composite instance.
--
--   **Formalization Note** Labels are `List ℕ` and their positions are taken with `List.idxOf` (`ix`). Node numbers in `mkC` are clamped by `cl` to $\{0, \dots, N\}$, which does not change numbers that are already below $N$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22), C.2 (pp. 22-24) and C.4 (pp. 24-27)

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget
import Definitions.hex_9a.hex_38.Def_BudgetCoreExchange_QSAT2

set_option autoImplicit false

/-!
# Raw (natural-number) encodings of the reductions of Appendix C

Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, proofs of
Theorems C.1, C.2 and C.4, pp. 21–27. The constructions of the four reduction steps, written on raw
data (numbers and lists of numbers) so that they can be run by a Turing machine:

* `Data`: a DNF formula `(n, m, terms)`, a literal being `(isY, index, sign)`; `dataQ φ` is the raw
  form of `φ`;
* `RFP`: a raw instance `(N, arcs, s, t, pairs, flags)`: `N` nodes, arcs as (tail, head) numbers,
  terminals, forbidden pairs as arc indices, and one prescribed-arc flag per arc;
* `RepAt D s t L Eb ι enum r`: the raw instance `r` numbers the typed instance `(D, s, t, L, Eb)`
  along an injective node numbering `ι` and a duplicate-free complete arc list `enum`;
* `rawpre` (preprocessing of Theorem C.1), `s1` (the instance of Theorem C.1), `st2` (three
  copies, Theorem C.2), `s3` (subdivision), `s4` (switch gadgets, Theorem C.4), `pipeline`
  (their composite), and `mkC rf k` (the completion instance coded by a raw instance and a budget).
-/

namespace IdentifyControl

namespace RawEncoding

open BudgetCoreExchange SwitchGadget

/-- A raw literal `(isY, index, sign)`. -/
abbrev Atom := Bool × ℕ × Bool

/-- A raw DNF formula `(n, m, terms)`. -/
abbrev Data := ℕ × ℕ × List (List Atom)

/-- The raw form of a literal. -/
def atom {n m : ℕ} (l : Lit n m) : Atom :=
  match l.1 with
  | Sum.inl i => (false, i.val, l.2)
  | Sum.inr j => (true, j.val, l.2)

/-- The raw form of a DNF formula. -/
def dataQ (φ : DNF) : Data := (φ.n, φ.m, φ.terms.map (List.map atom))

/-- a raw instance: number of nodes, arcs, `s`, `t`, pairs of arc indices, prescribed-arc flags -/
abbrev RFP := ℕ × List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List Bool

/-- `r` is the numbering of the typed instance `(D, s, t, L, Eb)` along `ι` and `enum` -/
def RepAt {V E : Type} [DecidableEq E] (D : Digraph V E) (s t : V) (L : List (E × E))
    (Eb : E → Bool) (ι : V → ℕ) (enum : List E) (r : RFP) : Prop :=
  Function.Injective ι ∧ (∀ v, ι v < r.1) ∧ enum.Nodup ∧ (∀ e, e ∈ enum) ∧
  r.2.1 = enum.map (fun e => (ι (D.tail e), ι (D.head e))) ∧ r.2.2.1 = ι s ∧ r.2.2.2.1 = ι t ∧
  r.2.2.2.2.1 = L.map (fun p => (enum.idxOf p.1, enum.idxOf p.2)) ∧ r.2.2.2.2.2 = enum.map Eb

/-- position of a label in a list of labels -/
def ix (l : List (List ℕ)) (a : List ℕ) : ℕ := @List.idxOf _ instBEqOfDecidableEq a l

/-- assemble a raw instance from node labels, labelled arcs, terminals and labelled pairs -/
def asm (Ln : List (List ℕ)) (Ea : List (List ℕ × List ℕ)) (s t : List ℕ) (El : List (List ℕ))
    (Lp : List (List ℕ × List ℕ)) (Eb : List Bool) : RFP :=
  (Ln.length, Ea.map (fun p => (ix Ln p.1, ix Ln p.2)), ix Ln s, ix Ln t,
   Lp.map (fun p => (ix El p.1, ix El p.2)), Eb)

/-- the raw copy map -/
def rnu (N s t c u : ℕ) : ℕ :=
  if c = 2 then 2 * N + u else if c = 0 then (if u = t then 2 * N + s else u)
  else (if u = s then s else if u = t then 2 * N + s else N + u)

/-- the raw three-copy stage -/
def st2 (r : RFP) : RFP :=
  (3 * r.1,
   (List.range 3).flatMap (fun c => r.2.1.map (fun p =>
     (rnu r.1 r.2.2.1 r.2.2.2.1 c p.1, rnu r.1 r.2.2.1 r.2.2.2.1 c p.2))),
   r.2.2.1, 2 * r.1 + r.2.2.2.1,
   r.2.2.2.2.1.map (fun q => (2 * r.2.1.length + q.1, 2 * r.2.1.length + q.2)) ++
     (((List.range r.2.1.length).flatMap (fun i => (List.range r.2.1.length).map (fun j => (i, j)))).filter
       (fun q => decide (q.1 ≠ q.2 ∧ (r.2.1.getD q.1 (0, 0)).1 = (r.2.1.getD q.2 (0, 0)).1))).flatMap
       (fun q => [(q.1, 2 * r.2.1.length + q.2), (r.2.1.length + q.1, 2 * r.2.1.length + q.2)]),
   (List.range 3).flatMap (fun c => r.2.1.map (fun _ => decide (c = 2))))

def jl (K k : ℕ) : List ℕ := if k < K then [2, k] else [1]

def tlen (d : Data) (j : ℕ) : ℕ := (d.2.2.getD j []).length

def KK (d : Data) : ℕ := d.1 + d.2.1 + d.2.2.length

def Ln1 (d : Data) : List (List ℕ) :=
  [[0], [1]] ++ (List.range (KK d)).map (fun k => [2, k]) ++
    (List.range d.1).flatMap (fun i => [[3, i, 0], [3, i, 1], [3, i, 2], [3, i, 3]]) ++
    (List.range d.2.1).flatMap (fun i => [[4, i, 0], [4, i, 1]]) ++
    (List.range d.2.2.length).flatMap (fun j => (List.range (tlen d j)).map (fun p => [5, j, p]))

def xr (K i : ℕ) : List (List ℕ × List ℕ) :=
  [(jl K i, [3, i, 0]), ([3, i, 0], [3, i, 1]), ([3, i, 1], jl K (i + 1)), (jl K i, [3, i, 2]),
   ([3, i, 2], [3, i, 3]), ([3, i, 3], jl K (i + 1)), ([0], [3, i, 0]), ([3, i, 1], [3, i, 2]),
   ([3, i, 3], [1])]

def yr (K n i : ℕ) : List (List ℕ × List ℕ) :=
  [(jl K (n + i), [4, i, 1]), ([4, i, 1], jl K (n + i + 1)), (jl K (n + i), [4, i, 0]),
   ([4, i, 0], jl K (n + i + 1))]

def wr (K n m j p : ℕ) : List (List ℕ × List ℕ) :=
  [(jl K (n + m + j), [5, j, p]), ([5, j, p], jl K (n + m + j + 1))]

def Ea1 (d : Data) : List (List ℕ × List ℕ) :=
  [([0], jl (KK d) 0)] ++ (List.range d.1).flatMap (xr (KK d)) ++
    (List.range d.2.1).flatMap (yr (KK d) d.1) ++
    (List.range d.2.2.length).flatMap (fun j => (List.range (tlen d j)).flatMap (wr (KK d) d.1 d.2.1 j))

def El1 (d : Data) : List (List ℕ) :=
  [[0]] ++ (List.range d.1).flatMap (fun i => [[1, i, 0], [1, i, 1], [1, i, 2], [1, i, 3], [1, i, 4],
      [1, i, 5], [1, i, 6], [1, i, 7], [1, i, 8]]) ++
    (List.range d.2.1).flatMap (fun i => [[2, i, 0], [2, i, 1], [2, i, 2], [2, i, 3]]) ++
    (List.range d.2.2.length).flatMap (fun j => (List.range (tlen d j)).flatMap
      (fun p => [[3, j, p, 0], [3, j, p, 1]]))

def litL (a : Atom) : List ℕ :=
  if a.1 then [2, a.2.1, if a.2.2 then 0 else 2] else [1, a.2.1, if a.2.2 then 0 else 3]

def Lp1 (d : Data) : List (List ℕ × List ℕ) :=
  (List.range d.1).flatMap (fun i => [([0], [1, i, 8]), ([1, i, 6], [1, i, 2]), ([1, i, 6], [1, i, 5])]) ++
    (List.range d.2.2.length).flatMap (fun j => (List.range (tlen d j)).map
      (fun p => (litL ((d.2.2.getD j []).getD p (false, 0, false)), [3, j, p, 0])))

/-- the raw Theorem C.1 stage -/
def s1 (d : Data) : RFP :=
  asm (Ln1 d) (Ea1 d) [0] [1] (El1 d) (Lp1 d) ((El1 d).map (fun _ => false))

/-- the raw preprocessing -/
def rawpre (d : Data) : Data :=
  (d.1 + 2, d.2.1 + 2, d.2.2.map (fun t => t ++ [(true, d.2.1, false), (true, d.2.1 + 1, false)]) ++
    [[(false, d.1, true), (true, d.2.1, true)], [(false, d.1 + 1, true), (true, d.2.1 + 1, true)]])

/-- the raw subdivision stage -/
def s3 (r : RFP) : RFP :=
  asm ((List.range r.1).map (fun v => [0, v]) ++ (List.range r.2.1.length).flatMap
        (fun e => (List.range (2 * r.2.2.2.2.1.length)).map (fun i => [1, e, i])))
    ((List.range r.2.1.length).flatMap (fun e => (List.range (2 * r.2.2.2.2.1.length + 1)).map (fun i =>
      (if i = 0 then [0, (r.2.1.getD e (0, 0)).1] else [1, e, i - 1],
       if i < 2 * r.2.2.2.2.1.length then [1, e, i] else [0, (r.2.1.getD e (0, 0)).2]))))
    [0, r.2.2.1] [0, r.2.2.2.1]
    ((List.range r.2.1.length).flatMap (fun e => (List.range (2 * r.2.2.2.2.1.length + 1)).map
      (fun i => [e, i])))
    ((List.range r.2.2.2.2.1.length).map (fun j =>
      ([(r.2.2.2.2.1.getD j (0, 0)).1, 2 * j + 1], [(r.2.2.2.2.1.getD j (0, 0)).2, 2 * j + 2])))
    ((List.range r.2.1.length).flatMap (fun e => (List.range (2 * r.2.2.2.2.1.length + 1)).map
      (fun _ => r.2.2.2.2.2.getD e false)))

def rlC : Rl → ℕ
  | .S => 0 | .T => 1 | .U1 => 2 | .U2 => 3 | .U3 => 4 | .S' => 5 | .T' => 6 | .U1' => 7
  | .U2' => 8 | .U3' => 9

def gaL : List Ga := [.sU3, .sU3', .u3U1', .u3'U1, .u1'T, .u1T, .s'U2', .s'U2, .u2'U3', .u2U3, .u3'T', .u3T']

def pairedR (P : List (ℕ × ℕ)) (e : ℕ) : Bool := decide (e ∈ P.flatMap (fun p => [p.1, p.2]))

def gaT : List (ℕ × ℕ) := gaL.map (fun q => (rlC q.tl, rlC q.hd))

def Ln4 (rr : RFP) : List (List ℕ) :=
  (List.range rr.1).map (fun v => [0, v]) ++ [[1], [2]] ++
    (List.range rr.2.2.2.2.1.length).flatMap (fun j => (List.range 10).map (fun q => [3, j, q]))

def sbR (rr : RFP) (j : ℕ) : List (List ℕ × List ℕ) :=
  [([0, (rr.2.1.getD (rr.2.2.2.2.1.getD j (0, 0)).1 (0, 0)).1], [3, j, 2]),
   ([0, (rr.2.1.getD (rr.2.2.2.2.1.getD j (0, 0)).2 (0, 0)).1], [3, j, 7]),
   ([3, j, 2], [3, j, 3]), ([3, j, 7], [3, j, 8]),
   ([3, j, 3], [0, (rr.2.1.getD (rr.2.2.2.2.1.getD j (0, 0)).1 (0, 0)).2]),
   ([3, j, 8], [0, (rr.2.1.getD (rr.2.2.2.2.1.getD j (0, 0)).2 (0, 0)).2])]

def Ea4 (rr : RFP) : List (List ℕ × List ℕ) :=
  (List.range rr.2.1.length).map (fun e => ([0, (rr.2.1.getD e (0, 0)).1],
      if pairedR rr.2.2.2.2.1 e then [0, (rr.2.1.getD e (0, 0)).1] else [0, (rr.2.1.getD e (0, 0)).2])) ++
    (List.range rr.2.2.2.2.1.length).flatMap (fun j => gaT.map (fun c => ([3, j, c.1], [3, j, c.2]))) ++
    (List.range rr.2.2.2.2.1.length).flatMap (sbR rr) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun i =>
      (if i = 0 then [1] else [3, i - 1, 1], if i < rr.2.2.2.2.1.length then [3, i, 0] else [0, rr.2.2.1])) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun i =>
      (if i < rr.2.2.2.2.1.length then [3, i, 6] else [0, rr.2.2.2.1], if i = 0 then [2] else [3, i - 1, 5]))

def El4 (rr : RFP) : List (List ℕ) :=
  (List.range rr.2.1.length).map (fun e => [0, e]) ++
    (List.range rr.2.2.2.2.1.length).flatMap (fun j => (List.range 12).map (fun q => [1, j, q])) ++
    (List.range rr.2.2.2.2.1.length).flatMap (fun j => [[2, j, 0], [2, j, 1], [3, j, 0], [3, j, 1],
      [4, j, 0], [4, j, 1]]) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun i => [5, i]) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun i => [6, i])

def sbB (rr : RFP) (j : ℕ) : List Bool :=
  [rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).1 false, rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).2 false,
   rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).1 false, rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).2 false,
   rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).1 false, rr.2.2.2.2.2.getD (rr.2.2.2.2.1.getD j (0, 0)).2 false]

def Eb4R (rr : RFP) : List Bool :=
  (List.range rr.2.1.length).map (fun e => rr.2.2.2.2.2.getD e false && !pairedR rr.2.2.2.2.1 e) ++
    (List.range rr.2.2.2.2.1.length).flatMap (fun _ => (List.range 12).map (fun _ => true)) ++
    (List.range rr.2.2.2.2.1.length).flatMap (sbB rr) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun _ => true) ++
    (List.range (rr.2.2.2.2.1.length + 1)).map (fun _ => true)

/-- the raw switch-gadget stage -/
def s4 (rr : RFP) : RFP := asm (Ln4 rr) (Ea4 rr) [1] [2] (El4 rr) [] (Eb4R rr)

def cl (N x : ℕ) : Fin (N + 1) := ⟨min x N, by omega⟩

/-- the completion instance coded by a raw instance and a budget -/
def mkC (rf : RFP) (k : ℕ) : CompletionInst where
  G := ⟨rf.1 + 1, rf.2.1.map (fun p => (cl rf.1 p.1, cl rf.1 p.2))⟩
  s := cl rf.1 rf.2.2.1
  t := cl rf.1 rf.2.2.2.1
  Ebar := Finset.univ.filter (fun i => rf.2.2.2.2.2.getD i.val false = true)
  k := k

/-- the composite raw reduction -/
def pipeline (d : Data) : RFP := s4 (s3 (st2 (s1 (rawpre d))))

end RawEncoding

end IdentifyControl


