-- Prove2me | Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
-- name    : QuantumUC_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:08.090341+00:00
-- url     : https://prove2.me/theorems/83a55745-5220-526b-87ee-2634707ac284
-- title:
--   Classical, quantum-polynomial-time, probabilistic-polynomial-time and QPPT machines (p. 11, Definitions 14, 16)
-- statement:
--   * A machine is **classical** if every $E^{(k)}$ is a classical superoperator on $H_{state}\otimes H_{class}\otimes H_{quant}$ (p. 17).
--   * **Quantum-polynomial-time** (p. 11: "a uniform sequence of quantum circuits $C_k$ implements $E^{(k)}_M$"; footnote 6: a deterministic Turing machine outputs the description of $C_k$ in time polynomial in $k$). Reading: there are a finite universal gate set, a polynomial-time generator and output widths such that, for all $k$ and $L$, the circuit written on $(1^k,1^L)$ — with each register encoded into $L+1$ qubits (a string $x$ of length $\le L$ as $x10\cdots0$), decoded at the output (a non-code word as $\varepsilon$) — equals $E^{(k)}$ on every density operator whose register contents have length $\le L$.
--   * **Probabilistic-polynomial-time** (Definition 14): $E^{(k)}$ is the classical superoperator of the randomized function computed by a polynomial-time machine from $(1^k,\text{state},\text{class},\text{quant},\text{coins})$ with a polynomial number of uniform coins.
--   * **QPPT** (Definition 16): a classical machine $M$ at identity $id$ for which a quantum-polynomial-time $\tilde M$ exists such that for every network $N$ (of machines), $N\cup\{M\}$ and $N\cup\{\tilde M\}$ are perfectly indistinguishable.
--
--   **Formalization Note** The paper's QPT sentence needs a reading because circuits act on finitely many qubits and the registers are unbounded; the reading is polynomial time in $k$ and in the length of the register contents, which makes the dummy adversary (which forwards messages of any length) quantum-polynomial-time, as asserted on p. 15. Turing machines, circuits and their channels are the published `QIndInf.Supplement`/`QiOPoQ` notions.
-- source:
--   arXiv:0910.2912v1, Section 2, p. 11 (footnote 6); Section 3, pp. 17, 19

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_66.hex_22.Def_QIndInf_Supplement_IsQPT
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Classical, quantum-polynomial-time, probabilistic-polynomial-time and QPPT machines

Unruh, arXiv:0910.2912v1: quantum-polynomial-time (p. 11 and footnote 6), classical machines
(p. 17), probabilistic-polynomial-time (Definition 14, p. 17), QPPT (Definition 16, p. 19).

**Quantum-polynomial-time (reading).** p. 11: "We call a machine `M` quantum-polynomial-time if
there is a uniform sequence of quantum circuits `C_k` such that for all `k`, the circuit `C_k`
implements the superoperator `E_M^{(k)}`" (footnote 6: uniform = a deterministic Turing machine
outputs the description of `C_k` in time polynomial in `k`). A circuit acts on finitely many qubits
while `E_M^{(k)}` acts on `ℂ^{{0,1}*}`-registers of unbounded length, so the paper's sentence needs a
reading. We use: the generating machine gets `1^k` and a length bound `1^L`; the circuit it writes
acts on the three registers encoded into `L + 1` qubits each (a string `x` with `|x| ≤ L` is the
code word `x 1 0^{L-|x|}`), and `E_M^{(k)}` agrees with the circuit's channel, decoded, on every
density operator supported on register contents of length `≤ L`. So a QPT machine runs in time
polynomial in `k` and in the length of its register contents (this makes the dummy adversary, which
forwards messages of any length, quantum-polynomial-time, as the paper asserts on p. 15). Turing
machines, poly-time generators, circuits over a finite universal gate set with poly-time computable
entries and their channels are the published `QIndInf.Supplement` / `QiOPoQ` notions.

**Probabilistic-polynomial-time (reading).** A classical machine is PPT if its randomized
transition function is computed by a deterministic polynomial-time machine from
`(1^k, state, class, quant, coins)` with uniformly random coins whose number is polynomial in `k`
plus the input length (Mathlib multi-stack machines, the published `PolyTimeComputable`).
-/

namespace QuantumUC

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel IsDensity)
open QAlgorithms.Complexity (PolyTimeComputable unary)

/-! ### Classical machines (p. 17) -/

/-- p. 17: a machine is classical if its state transition operators are classical superoperators
on `H_state ⊗ H_class ⊗ H_quant`. -/
def IsClassicalMachine (M : MachineOp) : Prop := ∀ k, IsClassicalSuperop (M k)

/-! ### Encoding registers into qubits -/

/-- The code word of a string `s` with `|s| < w` in `w` qubits: `s 1 0^{w-|s|-1}`. -/
def codeword (w : ℕ) (s : Str) : Fin w → Bool := fun i => (s ++ [true]).getD i.val false

/-- `a` is the code word of some string of length `< w` (exactly the nonzero words). -/
def IsCode (w : ℕ) (a : Fin w → Bool) : Prop := ∃ s : Str, s.length < w ∧ codeword w s = a

/-- The string encoded by a code word (`ε` for a non-code word). -/
def decodeWord (w : ℕ) (a : Fin w → Bool) : Str := if h : IsCode w a then Classical.choose h else []

/-- First, second and third block of `w + w + w` qubits. -/
def reg0 {w : ℕ} (a : Fin (w + w + w) → Bool) : Fin w → Bool :=
  fun i => a (Fin.castAdd w (Fin.castAdd w i))
/-- Second block. -/
def reg1 {w : ℕ} (a : Fin (w + w + w) → Bool) : Fin w → Bool :=
  fun i => a (Fin.castAdd w (Fin.natAdd w i))
/-- Third block. -/
def reg2 {w : ℕ} (a : Fin (w + w + w) → Bool) : Fin w → Bool :=
  fun i => a (Fin.natAdd (w + w) i)

/-- Kraus relation of the encoding of one register into `w` qubits: a string of length `< w` goes
to its code word (coherently), a longer string to `0^w` (incoherently). -/
def EncRel (w : ℕ) (x x' : Str) (a a' : Fin w → Bool) : Prop :=
  (x.length < w ∧ x'.length < w ∧ a = codeword w x ∧ a' = codeword w x') ∨
  (w ≤ x.length ∧ x' = x ∧ a = (fun _ => false) ∧ a' = (fun _ => false))

/-- Encoding of `H_state ⊗ H_class ⊗ H_quant` into `3w` qubits (a channel). -/
def regEnc (w : ℕ) : Superop Idx3 (Fin (w + w + w) → Bool) :=
  fun ρ a a' => ∑' x : Idx3, ∑' x' : Idx3,
    if EncRel w x.1 x'.1 (reg0 a) (reg0 a') ∧ EncRel w x.2.1 x'.2.1 (reg1 a) (reg1 a') ∧
        EncRel w x.2.2 x'.2.2 (reg2 a) (reg2 a') then ρ x x' else 0

/-- Kraus relation of the decoding of `w` qubits into one register: a code word goes to its string
(coherently), a non-code word to `ε` (incoherently). -/
def DecRel (w : ℕ) (a a' : Fin w → Bool) (x x' : Str) : Prop :=
  (IsCode w a ∧ IsCode w a' ∧ x = decodeWord w a ∧ x' = decodeWord w a') ∨
  (¬ IsCode w a ∧ a' = a ∧ x = [] ∧ x' = [])

/-- Decoding of `3w` qubits into `H_state ⊗ H_class ⊗ H_quant` (a channel). -/
def regDec (w : ℕ) : Superop (Fin (w + w + w) → Bool) Idx3 :=
  fun σ x x' => ∑ a : Fin (w + w + w) → Bool, ∑ a' : Fin (w + w + w) → Bool,
    if DecRel w (reg0 a) (reg0 a') x.1 x'.1 ∧ DecRel w (reg1 a) (reg1 a') x.2.1 x'.2.1 ∧
        DecRel w (reg2 a) (reg2 a') x.2.2 x'.2.2 then σ a a' else 0

/-- `ρ` is supported on register contents of length at most `L`. -/
def SupportedLen (L : ℕ) (ρ : Op Idx3) : Prop :=
  ∀ x y : Idx3, ρ x y ≠ 0 →
    x.1.length ≤ L ∧ x.2.1.length ≤ L ∧ x.2.2.length ≤ L ∧
    y.1.length ≤ L ∧ y.2.1.length ≤ L ∧ y.2.2.length ≤ L

/-! ### Quantum-polynomial-time (p. 11) -/

/-- **Quantum-polynomial-time machine** (p. 11, footnote 6; reading, see the module doc): there are
a finite universal gate set `G`, a polynomial-time generator `A` (the published `IsQPT`: halts on
every input within a polynomial number of steps) and output widths `wOut`, such that for all `k, L`
the circuit written by `A` on `(1^k, 1^L)` maps `3(L+1)` qubits to `3·wOut k L` qubits and, with
the register encodings, implements `E_M^{(k)}` on every density operator supported on register
contents of length `≤ L`. -/
def IsQPT (M : MachineOp) : Prop :=
  ∃ (G : QiOPoQ.GateSet) (A : Str) (wOut : ℕ → ℕ → ℕ),
    QIndInf.Supplement.IsUniversalGateSet G ∧ QIndInf.Supplement.IsQPT A ∧
    ∀ (k L : ℕ) (ρ : Op Idx3), IsDensity ρ → SupportedLen L ρ →
      M k ρ = regDec (wOut k L)
        (QIndInf.Supplement.algChan G A (tup [unary k, unary L])
          ((L + 1) + (L + 1) + (L + 1)) (wOut k L + wOut k L + wOut k L)
          (regEnc (L + 1) ρ))

/-! ### Probabilistic-polynomial-time (Definition 14) -/

/-- Parse a bitstring as a triple of bitstrings (`(ε, ε, ε)` if it is not one). -/
def decode3 (s : Str) : Idx3 :=
  match untup s with
  | some [a, b, c] => (a, b, c)
  | _ => ([], [], [])

/-- The total length of the register contents. -/
def size3 (x : Idx3) : ℕ := x.1.length + x.2.1.length + x.2.2.length

/-- The randomized function computed by the deterministic `f` with `r(k + |x|)` uniform coins. -/
def pptLaw (f : Str → Str) (r : Polynomial ℕ) (k : ℕ) (x : Idx3) : PMF Idx3 :=
  (PMF.uniformOfFintype (Fin (r.eval (k + size3 x)) → Bool)).map
    (fun coins => decode3 (f (tup [unary k, x.1, x.2.1, x.2.2, List.ofFn coins])))

/-- **Probabilistic-polynomial-time classical machine** (reading): `E_M^{(k)}` is the classical
superoperator of the randomized function `pptLaw f r k` for a polynomial-time computable `f` and a
polynomial number `r` of coins. -/
def IsPPT (M : MachineOp) : Prop :=
  ∃ (f : Str → Str) (r : Polynomial ℕ), PolyTimeComputable f ∧
    ∀ (k : ℕ) (ρ : Op Idx3), IsDensity ρ → M k ρ = classicalSuperop (pptLaw f r k) ρ

/-! ### QPPT machines (Definition 16) -/

/-- **Definition 16** (QPPT): a classical machine `M` (placed at identity `id`) is QPPT if there is
a quantum-polynomial-time machine `M̃` such that for every network `N`, `N ∪ {M}` and `N ∪ {M̃}`
are perfectly indistinguishable. Networks range over networks of machines. -/
def IsQPPTAt (id : Str) (M : MachineOp) : Prop :=
  IsClassicalMachine M ∧ ∃ M' : MachineOp, IsMachine M' ∧ IsQPT M' ∧
    ∀ N : Network, IsValidNet N →
      PerfIndist (Function.update N id (some M)) (Function.update N id (some M'))

end QuantumUC


