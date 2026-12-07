-- Prove2me | Definitions.hex_33.hex_ee.Def_QCatCVQC_Prelim_Compute
-- name    : QCatCVQC_Prelim_Compute
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:18.197642+00:00
-- url     : https://prove2.me/theorems/33ee8d9a-1224-51a5-8919-7ad88c5f7d48
-- title:
--   Strings, polynomial bounds, circuits, non-uniform QPT adversaries, computational indistinguishability
-- statement:
--   The computational layer. Classical computation is polynomial-time computability of functions on bit strings; tuples of strings are encoded by the published self-delimiting tuple code and decoded by `untup`. A function of $(\lambda,n)$ is **polynomially bounded** if it is at most a polynomial in $\lambda+n$; $g\ge1/\mathrm{poly}$ means $g(\lambda,n)\ge1/(p(\lambda+n)+1)$ for a polynomial $p$. Negligible functions are the published ones.
--
--   A **quantum circuit** on $m$ wires is a sequence of gate occurrences over a fixed gate set $G$; its unitary is the product of the gate matrices. A family of objects is **uniformly generated in polynomial time** when one polynomial-time classical algorithm writes their descriptions.
--
--   A **non-uniform QPT algorithm with quantum advice** on $L$ classical input bits loads the input, adds an advice state on polynomially many further qubits, applies a polynomial-size circuit and measures one output wire. Two ensembles of distributions on $L(\kappa)$-bit strings are **computationally indistinguishable** ($\approx_c$) if every such family has negligible distinguishing advantage.
--
--   This fixes the meaning of "QPT", "PPT", "negligible", "$1/\mathrm{poly}$" and "$\approx_c$" in every statement of the mission.
--
--   **Formalization Note** Adversaries are non-uniform with quantum advice, the standard post-quantum model.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 14 and 17-19 (PDF 17, 20-22), Sections 3.1 and 3.4; Definition 10 (p. 21), computational indistinguishability

import Mathlib
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_51.hex_a7.Def_QAdvFew_PoQOracle_Negligible
import Definitions.hex_c0.hex_bd.Def_QiOPoQ_chan
import Definitions.hex_ea.hex_a1.Def_QiOPoQ_encCirc
import Definitions.hex_66.hex_4a.Def_QiOPoQ_Supplement_IsUniversal
import Definitions.hex_81.hex_33.Def_QCatCVQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # The computational layer: strings, polynomial bounds, negligible functions, circuits,
non-uniform quantum adversaries with quantum advice, computational indistinguishability

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Sections 3.1 and 3.4 (pp. 14–19, PDF 17–22) and
Definition 10 (p. 21, PDF 24, "computational indistinguishability against QPT algorithms").

Classical computation is the published `PolyTimeComputable` on bit strings `Str`; tuples of
strings are encoded by the published self-delimiting `tup`; negligible functions are the published
`Negligible`. Quantum circuits are sequences of gate occurrences over a published `GateSet`, with the
published gate semantics `gateMat` and gate codes `encGate`. -/

/-- Decoding of the published tuple encoding `tup`: `untup (tup l) = l`. Bits are read in pairs
`1b`; the pair `00` closes a component; anything else ends the parse. -/
def untupAux : Str → Str → List Str
  | true :: b :: rest, cur => untupAux rest (cur ++ [b])
  | false :: false :: rest, cur => cur :: untupAux rest []
  | _, _ => []

/-- Decoding of `tup`. -/
def untup (s : Str) : List Str := untupAux s []

/-- The `j`-th component of a tuple-encoded string (empty if absent). -/
def comp (s : Str) (j : ℕ) : Str := (untup s).getD j []

/-- A string read as an `n`-bit vector (truncated or padded with `0`). -/
def bitsOf (n : ℕ) (s : Str) : Bits n := fun j => s.getD j.val false

/-- An `n`-bit vector as a string. -/
def strOf {n : ℕ} (b : Bits n) : Str := List.ofFn b

/-- The number encoded in unary by a string (its length). -/
def unaryVal (s : Str) : ℕ := s.length

/-- A natural number in binary, as a tuple component (self-delimiting via `tup`). -/
def encBin (n : ℕ) : Str := tup [Nat.bits n]

/-- `f : ℕ → ℕ` is polynomially bounded. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n

/-- `f : ℕ → ℕ → ℕ` is bounded by a polynomial in `(λ, n)`. -/
def PolyBounded2 (f : ℕ → ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ l n, f l n ≤ p.eval (l + n)

/-- `g(λ, n) ≥ 1/poly(λ, n)`: an inverse-polynomial lower bound. -/
def InvPolyLB2 (g : ℕ → ℕ → ℝ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ l n : ℕ, 1 / (((p.eval (l + n) : ℕ) : ℝ) + 1) ≤ g l n

/-- `g(n) ≥ 1/poly(n)`. -/
def InvPolyLB (g : ℕ → ℝ) : Prop := ∃ p : Polynomial ℕ, ∀ n : ℕ, 1 / (((p.eval n : ℕ) : ℝ) + 1) ≤ g n

/-- A sequence of gate occurrences over `G` on `m` wires, applied first to last. -/
abbrev GateSeq (G : GateSet) (m : ℕ) := List (Σ i : Fin G.k, Fin (G.arity i) ↪ Fin m)

/-- The unitary of a gate sequence, `U_{g_s} ⋯ U_{g_1}` (published gate semantics `gateMat`). -/
def seqU {G : GateSet} {m : ℕ} (gs : GateSeq G m) : Matrix (Bits m) (Bits m) ℂ :=
  gs.foldl (fun U g => gateMat g * U) 1

/-- The classical description of a gate sequence: the number of wires in unary, the gate count,
then the published code of each gate occurrence. Its length is at least the number of wires and the
number of gates, so a polynomial-time generator produces polynomial-size sequences. -/
def encSeq {G : GateSet} {m : ℕ} (gs : GateSeq G m) : Str :=
  encNat m ++ encNat gs.length ++ (gs.map encGate).flatten

/-- A family `F` of objects is **uniformly generated in polynomial time** w.r.t. the description
map `enc`: a single polynomial-time classical algorithm maps the input string `s` to the
description `enc (F s)`. -/
def IsUniform {α : Type*} (enc : α → Str) (F : Str → α) : Prop :=
  ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ s, g s = enc (F s)

/-- A **non-uniform quantum algorithm with quantum advice** on `L` classical input bits: the
classical input is loaded on wires `0, …, L−1`, an advice state on the `anc` remaining wires, a gate
sequence is applied and the wire `out` is measured; `1` is acceptance. -/
structure NUAlg (G : GateSet) (L : ℕ) where
  anc : ℕ
  gates : GateSeq G (L + anc)
  advice : Matrix (Bits anc) (Bits anc) ℂ
  out : Fin (L + anc)

/-- The projector onto wire `k` being `b`. -/
def wireProj {m : ℕ} (k : Fin m) (b : Bool) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.diagonal fun y => if y k = b then 1 else 0

/-- Acceptance probability of a non-uniform algorithm on the classical input `s`. -/
def NUAlg.accept {G : GateSet} {L : ℕ} (D : NUAlg G L) (s : Bits L) : ℝ :=
  accProb (wireProj D.out true)
    (seqU D.gates * kronBits (proj (ket s)) D.advice * (seqU D.gates)ᴴ)

/-- A **non-uniform QPT** family indexed by the security parameter: polynomially many advice
qubits and gates, the advice a density operator. -/
def IsNUQPT {G : GateSet} (L : ℕ → ℕ) (D : (κ : ℕ) → NUAlg G (L κ)) : Prop :=
  ∃ p : Polynomial ℕ, ∀ κ, (D κ).anc ≤ p.eval κ ∧ (D κ).gates.length ≤ p.eval κ ∧
    IsDensity (D κ).advice

/-- Distinguishing advantage of `D` between two weightings `P`, `Q` of the classical inputs. -/
def advantage {G : GateSet} {L : ℕ} (D : NUAlg G L) (P Q : Bits L → ℝ) : ℝ :=
  |∑ s, P s * D.accept s - ∑ s, Q s * D.accept s|

/-- **Computational indistinguishability against QPT algorithms** (`≈_c`, Definition 10, p. 21):
every non-uniform QPT distinguisher with quantum advice has negligible advantage between the two
ensembles of distributions on `L(κ)`-bit strings. -/
def CompIndist (G : GateSet) (L : ℕ → ℕ) (P Q : (κ : ℕ) → Bits (L κ) → ℝ) : Prop :=
  ∀ D : (κ : ℕ) → NUAlg G (L κ), IsNUQPT L D → Negligible fun κ => advantage (D κ) (P κ) (Q κ)

/-- The probability of an event under the uniform distribution on `{0,1}^c`. -/
def unifProb (c : ℕ) (E : Bits c → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / 2 ^ c

end QCatCVQC


