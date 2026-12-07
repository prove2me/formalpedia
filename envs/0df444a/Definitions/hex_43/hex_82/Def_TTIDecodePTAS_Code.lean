-- Prove2me | Definitions.hex_43.hex_82.Def_TTIDecodePTAS_Code
-- name    : TTIDecodePTAS_Code
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:21.760995+00:00
-- url     : https://prove2.me/theorems/438251f7-0e94-5a03-a459-fa4849f50e46
-- title:
--   2D TTI codes on the periodic $L\times L$ lattice, Pauli errors, syndromes, weight, distance, and the toric code
-- statement:
--   The lattice has vertices $(x,y)\in\mathbb Z_L\times\mathbb Z_L$ (periodic boundary conditions) and $q$ qubits on each vertex. Paulis are taken up to phase in the **symplectic representation**: a single-qubit Pauli is a pair $(x,z)\in\mathbb F_2^2$, an error $e$ assigns such a pair to every qubit, and multiplication is addition.
--
--   A **2D TTI code** is given, independently of $L$, by $q$ and a finite list of **plaquette templates**; template $k$ applies a Pauli to each qubit of each of the four corners $(dx,dy)\in\{0,1\}^2$ of a plaquette. On the $L\times L$ lattice the code has one stabilizer generator $s_{k,p}$ for every template $k$ and every plaquette $p$ (named by its lower-left vertex). Then
--
--   1. the **syndrome** of $e$ is $\sigma(e)_{k,p}=\langle s_{k,p},e\rangle$ (symplectic product: $1$ iff they anticommute);
--   2. the **weight** $|e|$ is the number of qubits on which $e$ acts non-trivially (a $Y$ costs $1$);
--   3. the **stabilizer group** is the $\mathbb F_2$-span of the generators, a **logical operator** has zero syndrome and lies outside it, and the **distance** $d(L)$ is the least weight of a logical operator;
--   4. $e$ is a **$(1+\varepsilon)$-approximation** for $\sigma$ if $\sigma(e)=\sigma$ and $|e|\le(1+\varepsilon)|e_0|$ for every $e_0$ with $\sigma(e_0)=\sigma$.
--
--   The code is a 2D TTI code in the paper's sense (`IsTwoDimTTI`) when its generators commute pairwise for all large $L$, it has **topological order** ($d(L)\to\infty$), and it has the **string-operator structure** of Sec. II: (i) for every error $e$ and dual-adjacent plaquettes $p,p'$ there is an operator supported on the corners of $p$ and $p'$ whose syndrome lives on $\{p,p'\}$ and agrees with that of $e$ on $p$ (an excitation is moved one step at weight $\le 6q=(4+2\cdot1)q$); (ii) a syndrome of some error that sits on a single plaquette $p$ is the syndrome of an error supported on the corners of $p$.
--
--   The **toric code** in TTI form has $q=2$ (the qubits of the edges to the right of and above a vertex), the plaquette $Z$ stabilizer and the vertex $X$ stabilizer shifted to the plaquette at its lower left.
--
--   **Formalization Note** The string-operator structure is the paper's coarse-grained normal form ("by coarse-graining sufficiently, such an operator can be made to have support only on qubits on the vertices adjacent to the path", p. 4), imported from the classification of 2D TTI codes [Yos11, Haa13, Bom14]; it is stated here as an explicit predicate rather than proved.
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Sec. II, pp. 3–5 (PDF 3–5), Fig. 1(a), Fig. 3(a)–(c)

import Mathlib

/-!
# 2D translation-invariant topological (TTI) stabilizer codes on the periodic `L × L` lattice

Gu, Wang, Kubica, *A polynomial-time approximation scheme for minimum-weight decoding of
topological codes*, arXiv:2606.18145, Section II (pp. 3–5) and Fig. 3(a)–(c).

**Formalization Note.**
* Lattice: vertices `(x, y) ∈ ZMod L × ZMod L` (periodic boundary conditions); `q` qubits per
  vertex, so a qubit is a pair `(vertex, j)` with `j : Fin q`.
* Paulis are taken up to phase in the symplectic representation: a single-qubit Pauli is a pair
  `(x-bit, z-bit) ∈ 𝔽₂ × 𝔽₂` (`X = (1,0)`, `Z = (0,1)`, `Y = (1,1)`); an error is a function from
  qubits to `𝔽₂ × 𝔽₂`; multiplication of Paulis is addition.
* Normal form of a TTI code (p. 3): every stabilizer generator sits on a plaquette and acts only on
  the qubits of its four corners. A code is a finite list of plaquette *templates* (data
  independent of `L`); the code on the `L × L` lattice has one generator for each template and each
  plaquette, the plaquette being named by its lower-left vertex `p`. When `L` is so small that
  corners coincide, the contributions of coinciding corners are added.
* Syndrome bit of a generator = symplectic product with the error; weight = number of qubits on
  which the error acts non-trivially (a `Y` costs `1`).
* The structural facts the paper imports from the classification of 2D TTI codes (pp. 4–5:
  excitations are moved by string operators supported on the vertices adjacent to the dual path;
  a neutral set of excitations at one location is annihilated locally) are the explicit predicate
  `HasStringOperators`; a 2D TTI code in the paper's sense is `IsTwoDimTTI`.
-/

namespace TTIDecodePTAS

open Finset

/-- A vertex (site) of the periodic `L × L` lattice. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- A qubit: a vertex together with the index `j < q` of one of the `q` qubits placed there. -/
abbrev Qubit (L q : ℕ) := Site L × Fin q

/-- A single-qubit Pauli up to phase: `(x-bit, z-bit)`. -/
abbrev Pauli1 := ZMod 2 × ZMod 2

/-- A Pauli operator (error) on all qubits, up to phase, in the symplectic representation. -/
abbrev Err (L q : ℕ) := Qubit L q → Pauli1

/-- A 2D translation-invariant code in plaquette normal form: `q` qubits per vertex and `nGen`
plaquette templates; `template k dx dy j` is the Pauli that the `k`-th template applies to qubit
`j` of the corner `(dx, dy) ∈ {0,1}²` of its plaquette (`(0,0)` the lower-left corner). -/
structure TTICode where
  q : ℕ
  nGen : ℕ
  template : Fin nGen → Fin 2 → Fin 2 → Fin q → Pauli1

/-- Index of a stabilizer generator of the code on the `L × L` lattice: a template `k` and the
lower-left vertex `p` of its plaquette. -/
abbrev Gen (C : TTICode) (L : ℕ) := Fin C.nGen × Site L

variable {L q : ℕ}

/-- The corner `p + (dx, dy)` of the plaquette with lower-left vertex `p`. -/
def corner (p : Site L) (dx dy : Fin 2) : Site L :=
  (p.1 + ((dx : ℕ) : ZMod L), p.2 + ((dy : ℕ) : ZMod L))

/-- The (at most four) corners of the plaquette with lower-left vertex `p`. -/
def plaquetteCorners (p : Site L) : Finset (Site L) :=
  (univ : Finset (Fin 2 × Fin 2)).image (fun t => corner p t.1 t.2)

/-- The stabilizer generator `(k, p)` as a Pauli vector. -/
def gen (C : TTICode) (L : ℕ) (g : Gen C L) : Err L C.q :=
  fun v => ∑ t : Fin 2 × Fin 2, if v.1 = corner g.2 t.1 t.2 then C.template g.1 t.1 t.2 v.2 else 0

/-- Symplectic product of two Paulis: `1` iff they anticommute. -/
def symp [NeZero L] (u v : Err L q) : ZMod 2 :=
  ∑ i, ((u i).1 * (v i).2 + (u i).2 * (v i).1)

/-- The syndrome `σ ∈ 𝔽₂^{generators}` of an error: bit `1` at the generators anticommuting with it
(the locations of excitations). -/
def syndrome (C : TTICode) [NeZero L] (e : Err L C.q) : Gen C L → ZMod 2 :=
  fun g => symp (gen C L g) e

/-- Support of an error: the qubits on which it acts non-trivially. -/
def supp [NeZero L] (e : Err L q) : Finset (Qubit L q) :=
  univ.filter (fun i => e i ≠ 0)

/-- Weight `|e|` of an error: the size of its support. -/
def weight [NeZero L] (e : Err L q) : ℕ := (supp e).card

/-- The error is supported on (the qubits of) the vertex set `V`. -/
def SupportedOn (e : Err L q) (V : Finset (Site L)) : Prop :=
  ∀ i, e i ≠ 0 → i.1 ∈ V

/-- Restriction `e|_V` of an error to the qubits on the vertex set `V`. -/
def restrictTo (V : Finset (Site L)) (e : Err L q) : Err L q :=
  fun i => if i.1 ∈ V then e i else 0

/-- The stabilizer group (up to phases): the `𝔽₂`-span of the generators. -/
def stabGroup (C : TTICode) (L : ℕ) : Submodule (ZMod 2) (Err L C.q) :=
  Submodule.span (ZMod 2) (Set.range (gen C L))

/-- A (non-trivial) logical operator: zero syndrome, not in the stabilizer group. -/
def IsLogical (C : TTICode) (L : ℕ) [NeZero L] (e : Err L C.q) : Prop :=
  syndrome C e = 0 ∧ e ∉ stabGroup C L

/-- The code distance on the `L × L` lattice: the least weight of a logical operator
(`⊤` if there is none). -/
noncomputable def distance (C : TTICode) (L : ℕ) [NeZero L] : ℕ∞ :=
  ⨅ (e : Err L C.q) (_ : IsLogical C L e), (weight e : ℕ∞)

/-- The generators of the code commute pairwise on every large enough lattice (a stabilizer code;
signs are not tracked). -/
def IsCommutingFamily (C : TTICode) : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ g g' : Gen C (n + 1), symp (gen C (n + 1) g) (gen C (n + 1) g') = 0

/-- Topological order (p. 3): the code distance grows with `L`. -/
def HasTopologicalOrder (C : TTICode) : Prop :=
  Filter.Tendsto (fun n : ℕ => distance C (n + 1)) Filter.atTop Filter.atTop

/-- Two plaquettes sharing an edge (one step on the dual lattice). -/
def DualAdj (p p' : Site L) : Prop :=
  p' = (p.1 + 1, p.2) ∨ p' = (p.1 - 1, p.2) ∨ p' = (p.1, p.2 + 1) ∨ p' = (p.1, p.2 - 1)

/-- The string-operator facts of Sec. II (pp. 4–5), in the paper's coarse-grained normal form.

1. *Transport.* The excitations that any error causes on a plaquette `p` can be moved to a
   dual-adjacent plaquette `p'` by an operator supported on the qubits of the corners of `p` and
   `p'` (the vertices adjacent to the dual path of length one, weight `≤ 6q = (4 + 2·1)q`): its
   syndrome lives on `{p, p'}` and agrees on `p` with the given excitations.
2. *Local neutrality.* If the syndrome of some error (a neutral set of excitations) sits on a
   single plaquette `p`, it is the syndrome of an error supported on the corners of `p`. -/
structure HasStringOperators (C : TTICode) : Prop where
  transport : ∀ (L : ℕ) [NeZero L] (e : Err L C.q) (p p' : Site L), DualAdj p p' →
    ∃ o : Err L C.q, SupportedOn o (plaquetteCorners p ∪ plaquetteCorners p') ∧
      (∀ g : Gen C L, syndrome C o g ≠ 0 → g.2 = p ∨ g.2 = p') ∧
      (∀ k : Fin C.nGen, syndrome C o (k, p) = syndrome C e (k, p))
  local_neutral : ∀ (L : ℕ) [NeZero L] (e : Err L C.q) (p : Site L),
    (∀ g : Gen C L, syndrome C e g ≠ 0 → g.2 = p) →
    ∃ o : Err L C.q, SupportedOn o (plaquetteCorners p) ∧ syndrome C o = syndrome C e

/-- A 2D TTI code in the sense of the paper (pp. 3–5): a commuting translation-invariant family in
plaquette normal form, with topological order, and with the string-operator structure of Sec. II. -/
def IsTwoDimTTI (C : TTICode) : Prop :=
  IsCommutingFamily C ∧ HasTopologicalOrder C ∧ HasStringOperators C

/-- Every qubit is in the support of at most `w` stabilizer generators (Lemma 10). -/
def IsWBounded (C : TTICode) (w : ℕ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (i : Qubit L C.q), (univ.filter (fun g : Gen C L => gen C L g i ≠ 0)).card ≤ w

/-- `e` is a `(1 + ε)`-approximation for the syndrome `σ`: it has syndrome `σ` and weight at most
`(1 + ε)|e₀|` for every error `e₀` with syndrome `σ` (in particular for a minimum-weight one). -/
def IsApprox (C : TTICode) [NeZero L] (σ : Gen C L → ZMod 2) (ε : ℝ) (e : Err L C.q) : Prop :=
  syndrome C e = σ ∧ ∀ e₀ : Err L C.q, syndrome C e₀ = σ → (weight e : ℝ) ≤ (1 + ε) * weight e₀

/-- The toric code in TTI form (p. 5, Fig. 3(a)–(c)): `q = 2` qubits per vertex (qubit `0` from the
horizontal edge to the right of the vertex, qubit `1` from the vertical edge above it); template `0`
is the vertex `X` stabilizer shifted to the plaquette at its lower left (it acts on both qubits of
corner `(1,1)`, qubit `0` of corner `(0,1)` and qubit `1` of corner `(1,0)`); template `1` is the
plaquette `Z` stabilizer (both qubits of corner `(0,0)`, qubit `0` of corner `(0,1)`, qubit `1` of
corner `(1,0)`). -/
def toricCode : TTICode where
  q := 2
  nGen := 2
  template := fun k dx dy j =>
    if k = 0 then
      (if (dx = 1 ∧ dy = 1) ∨ (dx = 0 ∧ dy = 1 ∧ j = 0) ∨ (dx = 1 ∧ dy = 0 ∧ j = 1)
        then ((1 : ZMod 2), (0 : ZMod 2)) else 0)
    else
      (if (dx = 0 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 1 ∧ j = 0) ∨ (dx = 1 ∧ dy = 0 ∧ j = 1)
        then ((0 : ZMod 2), (1 : ZMod 2)) else 0)

end TTIDecodePTAS


