-- Prove2me | Definitions.hex_dd.hex_f8.Def_FermiLindbladLearn_Cost
-- name    : FermiLindbladLearn_Cost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:03.872257+00:00
-- url     : https://prove2.me/theorems/ddf87d68-2e53-512c-8ac0-b3f9c232708e
-- title:
--   Declared machine models: straight-line real-RAM programs and binary SDP encodings for Turing-machine runtimes
-- statement:
--   Machine models for the computational-cost clauses (the paper names none). Arithmetic counts are lengths of straight-line real-RAM programs (unit-cost $+,-,\times,\div$, constants and comparison-select on real registers) for fixed input/output register layouts of coefficient arrays, derivative estimates and protocol records. SDP runtimes are Turing-machine running times (Mathlib's `TM2ComputableInPolyTime`) on a fixed self-delimiting binary encoding of rational instances (dimension, locality, sorted candidate-block codes, $\bar\alpha$, $\varepsilon_{\mathrm{SDP}}$, and the estimates over the sorted codes of the index sets) and of rational points; the comparison point of a decomposition (Appendix A.2) is also defined.
--
--   **Formalization Note** The input encoding contains $\varepsilon_{\mathrm{SDP}}$ in binary, so a running time polynomial in its length is polynomial in the input size and $\log(1/\varepsilon_{\mathrm{SDP}})$.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem 7.2, p. 27; Theorem C.4, p. 40; Proposition A.1, p. 33 and Appendix A.2, pp. 34–35

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Machine models for the computational-cost clauses

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1, Theorem 7.2 (`𝒪_k(m^k)` arithmetic operations,
p. 27), Theorem C.4 (streaming, calibration and inversion costs, SDP solvability, p. 40) and
Proposition A.1 (runtime of the certified SDP method, p. 33).

Declared machine models (the paper names none):
* arithmetic counts are lengths of straight-line real-RAM programs with unit-cost
  `+, −, ×, ÷` (`x/0 = 0`), constants and the comparison-select `if a > b then x else y` on
  `ℕ`-indexed real registers; inputs are written to fixed registers (real and imaginary parts
  separately), all other registers start at `0`, and outputs are read from fixed registers;
* SDP runtimes are Turing-machine running times (Mathlib's `Turing.TM2ComputableInPolyTime`) on
  a fixed self-delimiting binary encoding of the rational instance (numbers in binary, index sets
  listed explicitly by their codes), so that "polynomial in the input size and `log(1/ε_SDP)`"
  is polynomial in the length of the encoding (which contains `ε_SDP` in binary).
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {m : ℕ}

/-! ## Straight-line real-RAM programs -/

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
def runSLP (P : List Instr) (r : ℕ → ℝ) : ℕ → ℝ := P.foldl (fun r i => i.exec r) r

/-- `f` is computed, up to the relation `rel` on outputs (agreement on the relevant entries), by a
straight-line program of at most `len` instructions, for the input encoding `enc` and the output
decoding `dec`. -/
def SLPComputes {α β : Type} (enc : α → ℕ → ℝ) (dec : (ℕ → ℝ) → β) (rel : β → β → Prop)
    (f : α → β) (len : ℝ) : Prop :=
  ∃ P : List Instr, (P.length : ℝ) ≤ len ∧ ∀ a, rel (dec (runSLP P (enc a))) (f a)

/-- The binary code `Σ_{j ∈ s} 2^j` of a finite set of naturals below `n`. -/
def codeF {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ j ∈ s, 2 ^ (j : ℕ)

/-- Decoding of a label code. -/
def decLab (m : ℕ) (c : ℕ) : Lab m := Finset.univ.filter (fun a : Fin (2 * m) => c.testBit a.val)

/-- Decoding of a mode-set code. -/
def decModes (m : ℕ) (c : ℕ) : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => c.testBit j.val)

/-- Register layout (residues mod 10): a Majorana-coefficient array `y` occupies registers
`10·⟨c_A, c_B⟩` (real part) and `10·⟨c_A, c_B⟩ + 1` (imaginary part), `⟨·,·⟩ = Nat.pair`. -/
def encChi (y : Lab m → Lab m → ℂ) (r : ℕ) : ℝ :=
  let c := Nat.unpair (r / 10)
  if c.1 < 2 ^ (2 * m) ∧ c.2 < 2 ^ (2 * m) then
    if r % 10 = 0 then (y (decLab m c.1) (decLab m c.2)).re
    else if r % 10 = 1 then (y (decLab m c.1) (decLab m c.2)).im else 0
  else 0

/-- Register layout of derivative estimates: `ŝ_{ij}(S)` at `10·⟨c_S, ⟨i, j⟩⟩ + 2, 3`,
`Λ̂^{S|1}_{C,D}` at `10·⟨c_S, ⟨c_C, c_D⟩⟩ + 4, 5`. -/
def encDeriv (est : DerivEst m) (r : ℕ) : ℝ :=
  let c := Nat.unpair (r / 10)
  let d := Nat.unpair c.2
  if c.1 < 2 ^ m then
    if r % 10 = 2 ∧ d.1 < 3 ∧ d.2 < 3 then
      (est.1 (decModes m c.1) ⟨d.1 % 3, Nat.mod_lt _ (by norm_num)⟩
        ⟨d.2 % 3, Nat.mod_lt _ (by norm_num)⟩).re
    else if r % 10 = 3 ∧ d.1 < 3 ∧ d.2 < 3 then
      (est.1 (decModes m c.1) ⟨d.1 % 3, Nat.mod_lt _ (by norm_num)⟩
        ⟨d.2 % 3, Nat.mod_lt _ (by norm_num)⟩).im
    else if r % 10 = 4 ∧ d.1 < 2 ^ (2 * m) ∧ d.2 < 2 ^ (2 * m) then
      (est.2 (decModes m c.1) (decLab m d.1) (decLab m d.2)).re
    else if r % 10 = 5 ∧ d.1 < 2 ^ (2 * m) ∧ d.2 < 2 ^ (2 * m) then
      (est.2 (decModes m c.1) (decLab m d.1) (decLab m d.2)).im
    else 0
  else 0

/-- Decoding of derivative estimates from the layout of `encDeriv`. -/
def decDeriv (r : ℕ → ℝ) : DerivEst m :=
  (fun S i j => (r (10 * Nat.pair (codeF S) (Nat.pair i j) + 2) : ℂ) +
      (r (10 * Nat.pair (codeF S) (Nat.pair i j) + 3) : ℂ) * Complex.I,
   fun S C D => (r (10 * Nat.pair (codeF S) (Nat.pair (codeF C) (codeF D)) + 4) : ℂ) +
      (r (10 * Nat.pair (codeF S) (Nat.pair (codeF C) (codeF D)) + 5) : ℂ) * Complex.I)

/-- Decoding of a coefficient array: `G_{A,B}` from registers `10·⟨c_A, c_B⟩ + 6, 7`, `h_A` from
`10·c_A + 8, 9`. -/
def decCoeff (r : ℕ → ℝ) : CoeffArray m :=
  (fun A => (r (10 * codeF A + 8) : ℂ) + (r (10 * codeF A + 9) : ℂ) * Complex.I,
   fun A B => (r (10 * Nat.pair (codeF A) (codeF B) + 6) : ℂ) +
      (r (10 * Nat.pair (codeF A) (codeF B) + 7) : ℂ) * Complex.I)

/-- Agreement of derivative estimates on the queried entries: `ŝ_{ij}(S)` (`i < j`) and
`Λ̂^{S|1}_{C,D}` (`C, D ⊆ ℳ(S)`) for every learning region `S` (nonempty, `|S| ≤ k`,
`diam_G(S) ≤ R`). -/
def DerivAgree (G : SimpleGraph (Fin m)) (k R : ℕ) (e e' : DerivEst m) : Prop :=
  ∀ S, IsRegion G k R S → (∀ i j : Fin 3, i < j → e.1 S i j = e'.1 S i j) ∧
    ∀ C ⊆ Mset S, ∀ D ⊆ Mset S, e.2 S C D = e'.2 S C D

/-- Register layout of the records of a protocol (residues `0, 1` mod 10): the seed of sample `i`
at `10·⟨i, 0⟩`, the outcome bit (`0` or `1`) of block `b` at `10·⟨i, 1 + c_b⟩ + 1`. -/
def encRecord {M : ℕ} {Out : Type} (P : Protocol M Out) (ρ : P.Record) (r : ℕ) : ℝ :=
  let c := Nat.unpair (r / 10)
  if h : c.1 < P.N then
    if r % 10 = 0 ∧ c.2 = 0 then ((ρ ⟨c.1, h⟩).1 : ℕ)
    else if r % 10 = 1 ∧ 1 ≤ c.2 ∧ c.2 - 1 < 2 ^ M then
      (if (ρ ⟨c.1, h⟩).2 (decModes M (c.2 - 1)) then 1 else 0)
    else 0
  else 0

/-! ## Binary encodings for Turing-machine runtimes -/

/-- Self-delimiting encoding of a bit string (each bit doubled behind a `1` flag, `00` ends). -/
def bitsSD (l : List Bool) : List Bool := l.flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encN (n : ℕ) : List Bool := bitsSD (Computability.encodeNat n)

/-- Self-delimiting binary encoding of a rational number (sign, numerator, denominator). -/
def encQ (q : ℚ) : List Bool := [decide (q < 0)] ++ encN q.num.natAbs ++ encN q.den

/-- Encoding of a list of naturals (length first). -/
def encNatList (l : List ℕ) : List Bool := encN l.length ++ l.flatMap encN

/-- Rational data of an SDP instance on `m` modes: the candidate blocks, the supplied strength
bound `ᾱ`, the tolerance `ε_SDP`, and the rational estimates `h̃_A`, `G̃_{A,B}` (real and
imaginary parts). -/
structure RatSDPData (m : ℕ) where
  /-- candidate blocks `e` -/
  cand : Finset (Finset (Fin m))
  /-- the supplied strength bound `ᾱ` -/
  abar : ℚ
  /-- the tolerance `ε_SDP` -/
  eps : ℚ
  /-- Hamiltonian estimates `h̃_A` -/
  ht : Lab m → ℚ × ℚ
  /-- Kossakowski estimates `G̃_{A,B}` -/
  Gt : Lab m → Lab m → ℚ × ℚ

/-- The estimates of an instance as a coefficient array. -/
def RatSDPData.xt (d : RatSDPData m) : CoeffArray m :=
  (fun A => ((d.ht A).1 : ℂ) + ((d.ht A).2 : ℂ) * Complex.I,
   fun A B => ((d.Gt A B).1 : ℂ) + ((d.Gt A B).2 : ℂ) * Complex.I)

/-- The encoding of an instance: `m`, `k`, the sorted candidate codes, `ᾱ`, `ε_SDP`, then the
estimates over the sorted codes of the Hamiltonian and Kossakowski index sets. -/
def encInst (k : ℕ) (d : RatSDPData m) : List Bool :=
  encN m ++ encN k ++ encNatList ((d.cand.image codeF).sort (· ≤ ·)) ++ encQ d.abar ++
    encQ d.eps ++
    (((hIdx m k).image codeF).sort (· ≤ ·)).flatMap
      (fun c => encQ (d.ht (decLab m c)).1 ++ encQ (d.ht (decLab m c)).2) ++
    (((GIdx m k).image (fun p => Nat.pair (codeF p.1) (codeF p.2))).sort (· ≤ ·)).flatMap
      (fun c => encQ (d.Gt (decLab m c.unpair.1) (decLab m c.unpair.2)).1 ++
        encQ (d.Gt (decLab m c.unpair.1) (decLab m c.unpair.2)).2)

/-- A rational point of the SDP. -/
structure RatPoint (m : ℕ) where
  /-- Hamiltonian variables -/
  h : Lab m → ℚ
  /-- Kossakowski variables (real and imaginary parts) -/
  K : Finset (Fin m) → Fin 2 → Lab m → Lab m → ℚ × ℚ

/-- The point of the real SDP represented by a rational point. -/
def RatPoint.toPoint (pt : RatPoint m) : SDPPoint m :=
  ⟨fun A => (pt.h A : ℝ), fun e p A B => ((pt.K e p A B).1 : ℂ) + ((pt.K e p A B).2 : ℂ) * Complex.I⟩

/-- The encoding of a rational point: `ĥ` over the sorted Hamiltonian codes, then for each sorted
candidate block `e` and `p ∈ {0,1}` the entries of `K̂^{(e,p)}` over the sorted index pairs. -/
def encPoint (k : ℕ) (cand : Finset (Finset (Fin m))) (pt : RatPoint m) : List Bool :=
  (((hIdx m k).image codeF).sort (· ≤ ·)).flatMap (fun c => encQ (pt.h (decLab m c))) ++
    ((cand.image codeF).sort (· ≤ ·)).flatMap (fun ce =>
      [(0 : Fin 2), 1].flatMap (fun p =>
        ((((Iep (decModes m ce) p.val) ×ˢ (Iep (decModes m ce) p.val)).image
            (fun q => Nat.pair (codeF q.1) (codeF q.2))).sort (· ≤ ·)).flatMap (fun c =>
          encQ (pt.K (decModes m ce) p (decLab m c.unpair.1) (decLab m c.unpair.2)).1 ++
          encQ (pt.K (decModes m ce) p (decLab m c.unpair.1) (decLab m c.unpair.2)).2)))

/-- The SDP point of a decomposition (the comparison point of Appendix A.2): the canonical
Hamiltonian coefficients `h` of `gen D` and the Kossakowski blocks of `D`. -/
def pointOf (D : Decomp m) : SDPPoint m :=
  ⟨fun A => ((coeffs (gen D)).1 A).re, fun e p A B => (D e).K p A B⟩

end FermiLindbladLearn


