-- Prove2me | Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
-- name    : HypergraphUnreliability_FPRAS_EncodingParser
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:53:10.85822+00:00
-- url     : https://prove2.me/theorems/8310a234-65c8-52d8-9b7f-552900faa45b
-- title:
--   A total parser of the explicit input encoding
-- statement:
--   A total parser of the explicit binary encoding of inputs of Theorem 1.1, written with list operations that are polynomial-time in Complexitylib's calculus.
--
--   **Plain data.** An input is represented by plain data
--   $$d=(n,\ [(V_1,a_1,b_1),\dots,(V_m,a_m,b_m)],\ (\varepsilon_1,\varepsilon_2),\ (\delta_1,\delta_2)),$$
--   where $V_i$ is the incidence list of edge $i$ (as natural numbers) and $a_i/b_i$ its failure fraction. $\mathrm{toData}(x)$ is the plain data of an input $x$.
--
--   **Tokens.** The encoding of an input is a concatenation of self-delimiting number codes (the bit length $k$ in unary, a $0$, then $k$ binary digits). The tokenizer repeatedly reads one such code from the front of a word: it counts the $k$ leading ones, reads the $k$ digits after the separator, and drops $2k+1$ bits. It runs for as many rounds as the word has bits.
--
--   **Parser.** From the token list it reads $n$, skips the $n$ tokens of the vertex list, and reads $m$. It then reads $m$ edges, each as a count $k$, $k$ incidences, a numerator and a denominator, and finally the four numbers of $\varepsilon$ and $\delta$. Every count is capped by the number of remaining tokens, so the parser is total.
--
--   **Recognizer.** $\mathrm{isEncoding}(w)$ holds iff the parsed data $d$ of $w$ has $n\le|w|$, all incidences are $<n$, and re-encoding $d$ gives back $w$.
--
--   **Budget.** $\mathrm{totalBitsData}(d)$ computes from plain data the bit budget $r\,S\,n^2\cdot 2mL\,Q$ of the discrete protected-pair sampler.
--
--   **Formalization Note.** `encRawData` is the encoding of plain data by Complexitylib's framed pairs and lists with binary numbers. The capped re-encoding writes the vertex list $0,\dots,\min(c,n)-1$, so it is computable in polynomial time on all data.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance.

import Mathlib
import Definitions.hex_4f.hex_26.Def_HypergraphUnreliability_FPRAS_Instance
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List

/-!
A total parser of the explicit encoding `RawInstance.encode`, written with list operations that
have polynomial-time certificates in Complexitylib's calculus.
-/

namespace HypergraphUnreliability.FPRAS

namespace Parse

/-- Plain data of an input: `n`, the edges (incidence list, numerator, denominator of `p_e`),
`ε = (num, den)` and `δ = (num, den)`. -/
abbrev RawData : Type := ℕ × List (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ)

/-- The plain data of an input. -/
def toData (x : RawInstance) : RawData :=
  (x.n, x.edges.map (fun e => (e.verts.map Fin.val, (e.fail.num, e.fail.den))),
    (x.ε.num, x.ε.den), (x.δ.num, x.δ.den))

/-- The code of one edge: its incidence list, then the numerator and denominator of `p_e`. -/
def edgeCode (e : List ℕ × (ℕ × ℕ)) : List Bool :=
  natCode e.1.length ++ e.1.flatMap natCode ++ natCode e.2.1 ++ natCode e.2.2

/-- The encoding of plain data, with the vertex list `0, …, n - 1` truncated to `min n c`
entries (no truncation when `n ≤ c`). -/
def encodeCapped (c : ℕ) (d : RawData) : List Bool :=
  natCode d.1 ++ (List.range (min c d.1)).flatMap natCode ++
    (natCode d.2.1.length ++ d.2.1.flatMap edgeCode) ++
    (natCode d.2.2.1.1 ++ natCode d.2.2.1.2) ++ (natCode d.2.2.2.1 ++ natCode d.2.2.2.2)

/-- The number of leading `true`s of a word. -/
def leadTrue (u : List Bool) : ℕ := (u.takeWhile id).length

/-- Read one `natCode` from the front of the remaining word and append its value to the tokens. -/
def readTok (s : List Bool × List ℕ) : List Bool × List ℕ :=
  if s.1.isEmpty then s else
    (s.1.drop (2 * leadTrue s.1 + 1),
      s.2 ++ [Turing.MultiTapeTM.ofBits ((s.1.drop (leadTrue s.1 + 1)).take (leadTrue s.1))])

/-- The values of the `natCode`s that make up a word. -/
def tokens (w : List Bool) : List ℕ := (readTok^[w.length] (w, [])).2

/-- Read one edge from the front of the remaining tokens. -/
def readEdge (s : List ℕ × List (List ℕ × (ℕ × ℕ))) : List ℕ × List (List ℕ × (ℕ × ℕ)) :=
  (s.1.drop (min s.1.length (s.1.headD 0) + 3),
    s.2 ++ [((s.1.drop 1).take (min s.1.length (s.1.headD 0)),
      ((s.1.drop (min s.1.length (s.1.headD 0) + 1)).headD 0,
        (s.1.drop (min s.1.length (s.1.headD 0) + 2)).headD 0))])

/-- The edges read from the tokens that follow the vertex list. -/
def edgesOf (t : List ℕ) : List ℕ × List (List ℕ × (ℕ × ℕ)) :=
  readEdge^[min t.length (t.headD 0)] (t.drop 1, [])

/-- The tokens after the vertex list. -/
def afterVertices (t : List ℕ) : List ℕ := t.drop (min t.length (t.headD 0) + 1)

/-- Plain data read from a token list. -/
def parseTokens (t : List ℕ) : RawData :=
  (t.headD 0, (edgesOf (afterVertices t)).2,
    ((edgesOf (afterVertices t)).1.headD 0, ((edgesOf (afterVertices t)).1.drop 1).headD 0),
    (((edgesOf (afterVertices t)).1.drop 2).headD 0, ((edgesOf (afterVertices t)).1.drop 3).headD 0))

/-- The total parser: plain data read from any word. -/
def parseData (w : List Bool) : RawData := parseTokens (tokens w)

/-- Every incidence of the data is a vertex `< n`. -/
def wfData (d : RawData) : Bool := d.2.1.all (fun e => e.1.all (fun v => decide (v < d.1)))

/-- The word is the encoding of an input: its parsed data is well formed and encodes back to it. -/
def isEncoding (w : List Bool) : Bool :=
  decide ((parseData w).1 ≤ w.length) && wfData (parseData w) &&
    decide (encodeCapped w.length (parseData w) = w)

/-- The encoding of plain data used by the polynomial-time certificates. -/
def encRawData : RawData ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))

/-- The bit budget of the discrete sampler computed from plain data; it equals
`Discrete.totalBits x` on the data of `x`. -/
def totalBitsData (d : RawData) : ℕ :=
  let n := d.1
  let m := d.2.1.length
  let β := (d.2.1.map (fun e => Nat.size e.2.2 + 2)).sum
  let L := n * β + n
  let cε := (d.2.2.1.2 + d.2.2.1.1 - 1) / d.2.2.1.1
  let Q := Nat.size (64 * L * m * cε)
  let chainBits := L * (2 * m) * Q
  let sampleBits := n * n * chainBits
  let S := 512 * (n * (n - 1) / 2) * cε ^ 2 + 1
  let r := 2 * Nat.size d.2.2.2.2 + 1
  r * S * sampleBits

end Parse

end HypergraphUnreliability.FPRAS


