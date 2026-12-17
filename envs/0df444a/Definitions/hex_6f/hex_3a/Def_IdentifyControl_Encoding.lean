-- Prove2me | Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
-- name    : IdentifyControl_Encoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:12.882778+00:00
-- url     : https://prove2.me/theorems/6f3a8ce1-d963-5ccc-b8c0-6cfb91fc053d
-- title:
--   Binary codes of digraph instances and of the decision problems of Sections 4, 6 and Appendix C
-- statement:
--   Words over the alphabet $\{0,1,2\}$ (bits and a separator) code instances: natural numbers in binary followed by the separator; a digraph by its number of nodes, number of arcs and the list of (tail, head) pairs; an arc set by its incidence bit string. Instance types: $(G,s,t)$; $(G,s,t,S)$; $(G,s,t,k)$; Forbidden Pairs $s$-$t$-Path Interdiction $(D,s,t,\mathcal F,k)$ with $\mathcal F$ a list of pairs of distinct arcs; $(D,s,t,\mathcal F,\bar E,k)$ (Theorem C.2); $(D,s,t,\bar E,k)$ (Theorem C.4); an explicit list $X\subseteq\{0,1\}^m$ (Section 6), with $|X|$ the number of distinct listed vectors.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, §4, p. 9 (PDF 10); §6, p. 17 (PDF 18); Appendix C, pp. 21–24 (PDF 22–25)

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

namespace IdentifyControl

/-!
# Instances of the discrete problems and their binary codes

The discrete-input statements (arXiv:2602.16311v1, Theorems 4.3, 4.4, 4.10, 4.11, 6.2, C.1, C.2,
C.4 and Corollary 4.7) are about Turing machines (the published `CookPvsNP` model) working on codes
of instances. Codes are words over the three-letter alphabet `Sym = Fin 3`: `0` and `1` are bits
and `2` is a separator. Natural numbers are written in binary (least significant bit first),
followed by `2`; a digraph is coded by its number of nodes, its number of arcs and the list of arcs
(tail, head); an arc set by its incidence bit string.

**Formalization Note** The code of a digraph is polynomially related to the standard
adjacency-list code (it has length `Θ(log |V| + |E| log |V|)`, plus `|E|` for an arc set), so
polynomial time is the paper's notion of polynomial time. Words that code no instance belong to no
language below.
-/

/-- The alphabet of instance codes: bits `0`, `1` and the separator `2`. -/
abbrev Sym : Type := Fin 3

/-- A bit as a letter. -/
def bitSym (b : Bool) : Sym := if b then 1 else 0

/-- Binary code of a natural number (least significant bit first), terminated by the separator. -/
def encNat (n : ℕ) : List Sym := (Nat.bits n).map bitSym ++ [2]

/-- Code of a bit string, terminated by the separator. -/
def encBits (l : List Bool) : List Sym := l.map bitSym ++ [2]

/-- Code of a subset `S` of `{0, …, m − 1}`: its incidence bit string. -/
def encSet {m : ℕ} (S : Finset (Fin m)) : List Sym :=
  encBits (List.ofFn fun i => decide (i ∈ S))

/-- A **digraph instance** with node set `Fin n` and arcs `arcs[0], …, arcs[m−1]`, each a pair
(tail, head); parallel arcs and loops are allowed. -/
structure DigraphInst where
  /-- The number of nodes. -/
  n : ℕ
  /-- The arcs, as (tail, head) pairs; the arc set is `Fin arcs.length`. -/
  arcs : List (Fin n × Fin n)

namespace DigraphInst

/-- The digraph `(Fin n, Fin m)` of an instance. -/
def toDigraph (G : DigraphInst) : Digraph (Fin G.n) (Fin G.arcs.length) :=
  ⟨fun e => (G.arcs.get e).1, fun e => (G.arcs.get e).2⟩

/-- The code of a digraph: `n`, `m`, then tail and head of each arc. -/
def enc (G : DigraphInst) : List Sym :=
  encNat G.n ++ encNat G.arcs.length ++
    G.arcs.flatMap (fun p => encNat p.1.val ++ encNat p.2.val)

end DigraphInst

/-- An instance `(G, s, t)`: a digraph with two nodes. -/
structure STInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n

/-- The code of `(G, s, t)`. -/
def STInst.enc (I : STInst) : List Sym := I.G.enc ++ encNat I.s.val ++ encNat I.t.val

/-- An instance `(G, s, t, S)` of "is `S` identifying for `X^path_{G,s,t}`?". -/
structure IdTestInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n
  S : Finset (Fin G.arcs.length)

/-- The code of `(G, s, t, S)`. -/
def IdTestInst.enc (I : IdTestInst) : List Sym :=
  I.G.enc ++ encNat I.s.val ++ encNat I.t.val ++ encSet I.S

/-- An instance `(G, s, t, k)` of "is there an identifying set of size at most `k`?"
(Theorem 4.11). -/
structure BudgetInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n
  k : ℕ

/-- The code of `(G, s, t, k)`. -/
def BudgetInst.enc (I : BudgetInst) : List Sym :=
  I.G.enc ++ encNat I.s.val ++ encNat I.t.val ++ encNat I.k

/-- An instance `(D, s, t, 𝓕, k)` of Forbidden Pairs `s`-`t`-Path Interdiction
(arXiv:2602.16311v1, Appendix C, p. 21 (PDF 22)): `𝓕` is a list of pairs of distinct arcs
(`|F| = 2` for all `F ∈ 𝓕`). -/
structure FPInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n
  F : List (Fin G.arcs.length × Fin G.arcs.length)
  hF : ∀ p ∈ F, p.1 ≠ p.2
  k : ℕ

/-- The family `𝓕` of forbidden pairs as a set of two-element arc sets. -/
def FPInst.pairs (I : FPInst) : Set (Finset (Fin I.G.arcs.length)) :=
  {f | ∃ p ∈ I.F, f = {p.1, p.2}}

/-- The code of `(D, s, t, 𝓕, k)`. -/
def FPInst.enc (I : FPInst) : List Sym :=
  I.G.enc ++ encNat I.s.val ++ encNat I.t.val ++ encNat I.F.length ++
    I.F.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++ encNat I.k

/-- An instance `(D, s, t, 𝓕, Ē, k)` of the problem of Theorem C.2 (arXiv:2602.16311v1,
p. 22 (PDF 23)): `𝓕 ⊆ (E choose 2)` and `Ē ⊆ E`. -/
structure FPIdInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n
  F : List (Fin G.arcs.length × Fin G.arcs.length)
  hF : ∀ p ∈ F, p.1 ≠ p.2
  Ebar : Finset (Fin G.arcs.length)
  k : ℕ

/-- The family `𝓕` of forbidden pairs as a set of two-element arc sets. -/
def FPIdInst.pairs (I : FPIdInst) : Set (Finset (Fin I.G.arcs.length)) :=
  {f | ∃ p ∈ I.F, f = {p.1, p.2}}

/-- The code of `(D, s, t, 𝓕, Ē, k)`. -/
def FPIdInst.enc (I : FPIdInst) : List Sym :=
  I.G.enc ++ encNat I.s.val ++ encNat I.t.val ++ encNat I.F.length ++
    I.F.flatMap (fun p => encNat p.1.val ++ encNat p.2.val) ++ encSet I.Ebar ++ encNat I.k

/-- An instance `(D, s, t, Ē, k)` of the problem of Theorem C.4 (arXiv:2602.16311v1,
p. 24 (PDF 25)). -/
structure CompletionInst where
  G : DigraphInst
  s : Fin G.n
  t : Fin G.n
  Ebar : Finset (Fin G.arcs.length)
  k : ℕ

/-- The code of `(D, s, t, Ē, k)`. -/
def CompletionInst.enc (I : CompletionInst) : List Sym :=
  I.G.enc ++ encNat I.s.val ++ encNat I.t.val ++ encSet I.Ebar ++ encNat I.k

/-- An **explicitly listed** `X ⊆ {0,1}^E` (arXiv:2602.16311v1, §6, p. 17 (PDF 18)): the ground
set is `Fin m` and `X` is given as a list of 0/1 vectors. -/
structure ExplicitInst where
  m : ℕ
  X : List (Fin m → Bool)

namespace ExplicitInst

/-- The set `X ⊆ {0,1}^E ⊆ ℝ^E` listed by the instance. -/
def toSet (I : ExplicitInst) : Set (Fin I.m → ℝ) :=
  {y | ∃ x ∈ I.X, y = fun e => if x e then 1 else 0}

/-- `|X|`: the number of distinct listed vectors. -/
def card (I : ExplicitInst) : ℕ := I.X.toFinset.card

/-- The code of the list: `m`, the length of the list, then each vector as a bit string. -/
def enc (I : ExplicitInst) : List Sym :=
  encNat I.m ++ encNat I.X.length ++ I.X.flatMap (fun x => encBits (List.ofFn x))

end ExplicitInst

end IdentifyControl


