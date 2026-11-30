-- Prove2me | Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
-- name    : rsg_paper_complexity
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-28T19:23:44.852857+00:00
-- url     : https://prove2.me/theorems/c3ddc2a3-b8f5-576b-8291-8c6955da594b
-- title:
--   Recognition languages, explicit time bounds and chart encodings
-- statement:
--   Computational vocabulary for the recognition problems, extending the published module `rsg_recognition_core` (graph words, the RSG and $3$-SAT languages, polynomial time, $\mathsf{NP}$ and many-one reductions).
--
--   1. **Languages.** VIG and EIG recognition are the sets of graph words whose graph is a vertex (resp. edge) involutive graph.
--   2. **Promise hardness.** A language $M$ is $\mathsf{NP}$-hard on a class $P$ of words when every $\mathsf{NP}$ language reduces to $M$ by a polynomial-time many-one reduction all of whose outputs lie in $P$.
--   3. **Explicit time.** A machine *runs within* $T$ on $w$ when it halts with the encoded output after at most $T$ steps. A language is *decided within* $T(w)$ (on a class $P$) when one machine decides it correctly and within $T(w)$ steps on every word (of $P$).
--   4. **Formula size.** For a $3$-CNF formula $\varphi$, $s(\varphi)$ is the number of distinct variables plus the number of clauses; a word that encodes no formula is assigned its length. $3$-SAT is decidable in time $2^{O(s^{e})}$ when for some constant $C$ it is decided within
--   $$2^{C(s+1)^{e}}\,(|w|+1)^{C}$$
--   steps.
--   5. **Chart encodings.** A chart on $\{0,\dots,n-1\}$ is written as $d$ and $r$ in unary followed by the coordinates of each vertex; a list of permutations as its length in unary followed by the permutation matrices; a chart instance as the framed graph word followed by the chart.
--
--   **Formalization Note** The factor $(|w|+1)^C$ accounts for reading the input, since variable indices are unbounded in the binary formula encoding.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 3.3, Theorems 4.1, 4.2, 5.2, 5.3 and Corollary 5.4 (computational statements); size s of a 3-CNF formula as in Theorem 5.2

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace RSGPaper

open RSGRecognition

/-! ### Languages of the paper -/

/-- Encodings (unary order, row-major adjacency matrix) of vertex involutive graphs. -/
def vigLanguage (w : Word) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    w = graphWord G adj ∧ IsVIG G

/-- Encodings of edge involutive graphs. -/
def eigLanguage (w : Word) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    w = graphWord G adj ∧ IsEIG G

/-- NP-hardness on a promise class `P`: every NP language reduces to `M` by a polynomial-time
many-one reduction whose every output satisfies `P`. -/
def NPHardOn (P : Word → Prop) (M : Language) : Prop :=
  ∀ L : Language, InNP L → ∃ reduce : Word → Word,
    PolyTime wordEncoding.encode reduce ∧ (∀ w, P (reduce w)) ∧ ∀ w, L w ↔ M (reduce w)

/-! ### Explicit time bounds -/

/-- The bundled multi-stack machine `M` (input and output alphabets identified with `Bool`),
started on the word `w`, halts with the encoding `out (f w)` of the value `f w` after at most
`T` steps. -/
def RunsWithin {β : Type} (out : β → Word) (M : Turing.TM2ComputableAux Bool Bool)
    (f : Word → β) (w : Word) (T : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ T ∧
    Nonempty (Turing.TM2OutputsInTime M.tm (w.map M.inputAlphabet.invFun)
      (some ((out (f w)).map M.outputAlphabet.invFun)) m)

/-- `L` is decided on the inputs satisfying `P` by one deterministic finite multi-stack machine
that halts on each such input `w` within `T w` steps. -/
def DecidesOnWithin (P : Word → Prop) (L : Language) (T : Word → ℝ) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
    ∀ w, P w → (dec w = true ↔ L w) ∧ RunsWithin Computability.encodeBool M dec w (T w)

/-- `L` is decided on all words within `T w` steps. -/
def DecidesWithin (L : Language) (T : Word → ℝ) : Prop :=
  DecidesOnWithin (fun _ => True) L T

/-! ### The size of a 3-CNF formula -/

/-- The variables occurring in a formula, without repetition. -/
def formulaVars (φ : Formula) : List ℕ :=
  (φ.flatMap fun c => (List.ofFn c).map Prod.fst).dedup

/-- `s` = number of distinct variables plus number of clauses. -/
def formulaSize (φ : Formula) : ℕ := (formulaVars φ).length + φ.length

open Classical in
/-- The size of an input word: `s` of the formula it encodes, and the word length for words
that encode no formula. -/
noncomputable def threeSATSize (w : Word) : ℕ :=
  if h : ∃ φ : Formula, w = formulaWord φ then formulaSize h.choose else w.length

/-- The time bound `2^{C·(s+1)^{e}} · (|w|+1)^C` for an exponent `e`. -/
noncomputable def satTimeBound (C : ℕ) (e : ℝ) (w : Word) : ℝ :=
  (2 : ℝ) ^ ((C : ℝ) * ((threeSATSize w : ℝ) + 1) ^ e) * ((w.length : ℝ) + 1) ^ C

/-- 3-SAT is decidable in deterministic time `2^{O(s^{e})} · poly(|w|)`. -/
def ThreeSATInTimeExp (e : ℝ) : Prop :=
  ∃ C : ℕ, DecidesWithin threeSAT (satTimeBound C e)

/-! ### Chart and generator encodings -/

/-- The bits of a binary vector. -/
def bitsOf {m : ℕ} (x : Fin m → ZMod 2) : Word :=
  List.ofFn fun i => decide (x i = 1)

/-- A chart on `Fin n`: `d` and `r` in unary, then the chart coordinates
(position bits, then label bits) of the vertices `0, …, n-1` in order. -/
def chartWord {n : ℕ} (ch : BinaryChart (Fin n)) : Word :=
  List.replicate ch.d true ++ [false] ++ List.replicate ch.r true ++ [false] ++
    (List.ofFn fun i : Fin n => bitsOf (ch.coord i).1 ++ bitsOf (ch.coord i).2).flatten

/-- A list of permutations of `Fin n`: the number of permutations in unary, then each
permutation matrix in row-major order (entry `(i, j)` is `true` iff `g i = j`). -/
def permsWord {n : ℕ} (gs : List (Equiv.Perm (Fin n))) : Word :=
  List.replicate gs.length true ++ [false] ++
    (gs.map fun g => (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      decide (g i = j)).flatten).flatten

/-- An instance of recognition in a supplied chart: the framed graph word, then the chart. -/
def chartInstanceWord {n : ℕ} (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
    (ch : BinaryChart (Fin n)) : Word :=
  frame (graphWord G adj) ++ chartWord ch

end RSGPaper


