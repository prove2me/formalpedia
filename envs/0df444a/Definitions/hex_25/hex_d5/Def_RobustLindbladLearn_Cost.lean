-- Prove2me | Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
-- name    : RobustLindbladLearn_Cost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:50.337932+00:00
-- url     : https://prove2.me/theorems/25d51ec1-a909-58c5-8c7b-d9d7d72f3fd7
-- title:
--   Unit-cost real-RAM straight-line programs and register layout for the classical-cost clauses
-- statement:
--   Declared machine model for the classical-cost clauses (S7): straight-line programs of unit-cost real-RAM instructions (constants, +, −, ×, ÷ with x/0 = 0, comparison-select) on ℕ-indexed registers; SLPComputes (a program of at most len instructions computes a map up to a relation on decoded outputs, for every input in a domain); codes of Pauli strings and regions; input encodings of local coefficient sums, physical arrays and PTM estimates; output decodings of χ-arrays, physical arrays, sets, SDP points and Hamiltonian vectors.
--
--   **Formalization Note** The paper names only unit-cost real arithmetic (p. 62); counts cover recovery from estimates only (p. 3).
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, p. 3, Lemma 3.5, Proposition 5.1, p. 62

import Mathlib
import Definitions.hex_64.hex_e7.Def_RobustLindbladLearn_SDP
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Machine model of the classical-cost clauses

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2: "the stated classical runtime
covers only coefficient recovery from estimated PTM entries" (p. 3); the `O_k(n^k)` scans and
inversions (Lemma 3.5, Lemma 3.9, Theorem 4.6), `O_k(|Ω|)` postprocessing (Corollary 3.11), and
the SDP arithmetic count under "unit-cost real arithmetic" (Proposition 5.1, p. 62).

Declared machine model (S7 of the brief; the paper names none beyond unit-cost real arithmetic):
arithmetic counts are lengths of straight-line real-RAM programs with unit-cost `+, −, ×, ÷`
(`x/0 = 0`), constants and the comparison-select `if a > b then x else y`, on `ℕ`-indexed real
registers. Inputs are written to fixed registers (real and imaginary parts separately), every
other register starts at `0`, and outputs are read from fixed registers. A program may depend on
the supplied inputs of its protocol (`n`, `k`, `ν`, `λ`, `Ω`, `ᾱ`, `ξ`, …).

Register layout (residues mod 12, `⟨·,·⟩ = Nat.pair`, `c(P) = Σ_j P_j 4^j` the code of a Pauli
string): input arrays `ŷ_{P,Q}` at `12⟨c(P),c(Q)⟩ + 0, 1`; output arrays `χ̂_{P,Q}` at `+ 2, 3`;
`h_P` at `12 c(P) + 4, 5`; `G_{P,Q}` at `12⟨c(P),c(Q)⟩ + 6, 7`; the indicator of an output set at
`12⟨c(P),c(Q)⟩ + 8`; SDP blocks `X^e_{P,Q}` at `12⟨c(e),⟨c(P),c(Q)⟩⟩ + 9, 10` (`c(e) = Σ_{j∈e} 2^j`);
SDP Hamiltonian variables `h̃_P` at `12 c(P) + 11`.
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- One unit-cost real-RAM instruction on `ℕ`-indexed real registers. -/
inductive Instr where
  /-- `r[dst] := c` -/
  | const (dst : ℕ) (c : ℝ)
  /-- `r[dst] := r[a] + r[b]` -/
  | add (dst a b : ℕ)
  /-- `r[dst] := r[a] − r[b]` -/
  | sub (dst a b : ℕ)
  /-- `r[dst] := r[a] · r[b]` -/
  | mul (dst a b : ℕ)
  /-- `r[dst] := r[a] / r[b]` (`/0 = 0`) -/
  | div (dst a b : ℕ)
  /-- `r[dst] := if r[a] > r[b] then r[x] else r[y]` -/
  | selGt (dst a b x y : ℕ)

/-- Execution of one instruction. -/
def Instr.exec : Instr → (ℕ → ℝ) → (ℕ → ℝ)
  | .const d c, r => Function.update r d c
  | .add d a b, r => Function.update r d (r a + r b)
  | .sub d a b, r => Function.update r d (r a - r b)
  | .mul d a b, r => Function.update r d (r a * r b)
  | .div d a b, r => Function.update r d (r a / r b)
  | .selGt d a b x y, r => Function.update r d (if r b < r a then r x else r y)

/-- Execution of a straight-line program. -/
def runSLP (prog : List Instr) (r : ℕ → ℝ) : ℕ → ℝ := prog.foldl (fun r i => i.exec r) r

/-- `f` is computed, up to the relation `rel` between the decoded output and `f a`, by a
straight-line program of at most `len` instructions, for every input `a` satisfying `dom`, with
input encoding `enc` and output decoding `dec`. -/
def SLPComputes {α β γ : Type} (dom : α → Prop) (enc : α → ℕ → ℝ) (dec : (ℕ → ℝ) → γ)
    (rel : γ → β → Prop) (f : α → β) (len : ℝ) : Prop :=
  ∃ prog : List Instr, (prog.length : ℝ) ≤ len ∧ ∀ a, dom a → rel (dec (runSLP prog (enc a))) (f a)

/-! ## Codes and register layout -/

/-- The code `c(P) = Σ_j P_j 4^j` of a Pauli string. -/
def pcode (P : Pauli n) : ℕ := ∑ j : Fin n, (P j).val * 4 ^ (j : ℕ)

/-- The code `c(e) = Σ_{j ∈ e} 2^j` of a region. -/
def rcode (e : Finset (Fin n)) : ℕ := ∑ j ∈ e, 2 ^ (j : ℕ)

/-- Register of the pair `(P, Q)` in slot `s`. -/
def regPair (P Q : Pauli n) (s : ℕ) : ℕ := 12 * Nat.pair (pcode P) (pcode Q) + s

/-- Input encoding of an array: `ŷ_{P,Q}` for `(P, Q) ∈ I°_k` (real part in slot 0, imaginary part
in slot 1); all other registers `0`. -/
def encArr (k : ℕ) (y : Arr n) (r : ℕ) : ℝ :=
  if h : ∃ v ∈ Iok n k, r = regPair v.1 v.2 0 ∨ r = regPair v.1 v.2 1 then
    (if r % 12 = 0 then (y h.choose.1 h.choose.2).re else (y h.choose.1 h.choose.2).im)
  else 0

/-- Input encoding of a physical array `x̂ = (ĥ, Ĝ)` (slots 4–7) on `P°_{≤k}` and `V_G`. -/
def encCoeff (k : ℕ) (x : CoeffArray n) (r : ℕ) : ℝ :=
  if h : ∃ P ∈ hIdx n k, r = 12 * pcode P + 4 ∨ r = 12 * pcode P + 5 then
    (if r % 12 = 4 then (x.1 h.choose).re else (x.1 h.choose).im)
  else if h' : ∃ v ∈ GIdx n k, r = regPair v.1 v.2 6 ∨ r = regPair v.1 v.2 7 then
    (if r % 12 = 6 then (x.2 h'.choose.1 h'.choose.2).re else (x.2 h'.choose.1 h'.choose.2).im)
  else 0

/-- Decoding of an output χ-array (slots 2, 3). -/
def decArr (r : ℕ → ℝ) : Arr n :=
  fun P Q => (r (regPair P Q 2) : ℂ) + (r (regPair P Q 3) : ℂ) * Complex.I

/-- Decoding of an output physical array (slots 4–7). -/
def decCoeff (r : ℕ → ℝ) : CoeffArray n :=
  (fun P => (r (12 * pcode P + 4) : ℂ) + (r (12 * pcode P + 5) : ℂ) * Complex.I,
   fun P Q => (r (regPair P Q 6) : ℂ) + (r (regPair P Q 7) : ℂ) * Complex.I)

/-- Decoding of an output χ-array together with a physical array. -/
def decChiCoeff (r : ℕ → ℝ) : Arr n × CoeffArray n := (decArr r, decCoeff r)

/-- Decoding of an output subset of `I°_k` (slot 8: membership iff the register is positive). -/
def decSet (k : ℕ) (r : ℕ → ℝ) : Finset (Pauli n × Pauli n) :=
  (Iok n k).filter (fun v => 0 < r (regPair v.1 v.2 8))

/-- Decoding of an output set together with a χ-array. -/
def decSetArr (k : ℕ) (r : ℕ → ℝ) : Finset (Pauli n × Pauli n) × Arr n := (decSet k r, decArr r)

/-- Decoding of an SDP point (slots 9–11). -/
def decPoint (r : ℕ → ℝ) : SDPPoint n :=
  ⟨fun P => r (12 * pcode P + 11),
   fun e P Q => (r (12 * Nat.pair (rcode e) (Nat.pair (pcode P) (pcode Q)) + 9) : ℂ) +
     (r (12 * Nat.pair (rcode e) (Nat.pair (pcode P) (pcode Q)) + 10) : ℂ) * Complex.I⟩

/-- Agreement of χ-arrays on `I°_k`. -/
def ArrAgree (k : ℕ) (z w : Arr n) : Prop := ∀ v ∈ Iok n k, z v.1 v.2 = w v.1 v.2

/-- Agreement of χ-arrays on `I°_k` and of physical arrays on `P°_{≤k}` and `V_G`. -/
def ChiCoeffAgree (k : ℕ) (a b : Arr n × CoeffArray n) : Prop :=
  ArrAgree k a.1 b.1 ∧ CoeffClose k 0 a.2 b.2

/-- Agreement of physical arrays on `P°_{≤k}` and `V_G`. -/
def CoeffAgree (k : ℕ) (x y : CoeffArray n) : Prop := CoeffClose k 0 x y

/-- Agreement of (set, array) outputs: equal sets and equal arrays on `I°_k`. -/
def SetArrAgree (k : ℕ) (a b : Finset (Pauli n × Pauli n) × Arr n) : Prop :=
  a.1 = b.1 ∧ ArrAgree k a.2 b.2

/-- Input encoding of PTM estimates `L̂_{A,B}` for all pairs with `|supp A ∪ supp B| ≤ k`
(slots 0, 1). -/
def encPTM (k : ℕ) (Lh : Arr n) (r : ℕ) : ℝ :=
  if h : ∃ v : Pauli n × Pauli n, (suppPair v.1 v.2).card ≤ k ∧
      (r = regPair v.1 v.2 0 ∨ r = regPair v.1 v.2 1) then
    (if r % 12 = 0 then (Lh h.choose.1 h.choose.2).re else (Lh h.choose.1 h.choose.2).im)
  else 0

/-- Decoding of an output Hamiltonian coefficient vector (slots 4, 5). -/
def decHam (r : ℕ → ℝ) : Pauli n → ℂ :=
  fun P => (r (12 * pcode P + 4) : ℂ) + (r (12 * pcode P + 5) : ℂ) * Complex.I

end RobustLindbladLearn


