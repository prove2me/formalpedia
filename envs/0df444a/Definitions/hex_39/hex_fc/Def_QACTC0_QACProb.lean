-- Prove2me | Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
-- name    : QACTC0_QACProb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:31.254331+00:00
-- url     : https://prove2.me/theorems/39fcb56f-50ea-5dad-b2d7-99b2b33d0649
-- title:
--   Measurement probabilities, input placements and copies, QAC size, $\mathsf{EQAC}^0$, exact fanout
-- statement:
--   The QAC computation model of §2 (pp. 9–10), on the published circuits `GeoQAC.QACCircuit`.
--
--   * $\Pr[\text{qubit } o \text{ of } M v \text{ reads } b]=\sum_{y:\,y_o=b}|(Mv)_y|^2$; the acceptance probability is the probability of reading $1$.
--   * Inputs sit at an injective placement `inp` of the input positions into the qubits; every other qubit starts in $|0\rangle$ (the paper's $|x\rangle|0^a\rangle|0\rangle$, qubits in any order). $m$ identical copies of $x\in\{0,1\}^n$ are the input $(j,i)\mapsto x_i$ on $[m]\times[n]$; $m$ arbitrary blocks $X_1,\dots,X_m$ are $(j,i)\mapsto (X_j)_i$.
--   * The size of a QAC circuit is its number of qubits plus gates (generalized CZ gates and non-identity one-qubit gates, published `GeoQAC.Supplement.gateCount`).
--   * $L\in\mathsf{EQAC}^0$ (p. 10): some depth $d$ and $k$ such that for every $n$ a depth-$d$ QAC circuit on at most $k(n+1)^k$ qubits computes $L_n$ exactly (published `GeoQAC.ComputesExactly`, garbage allowed) from $|0\rangle$ ancillas. ($\mathsf{BQAC}^0$ is the published `GeoQAC.Supplement.InQAC0`.)
--   * $C$ **exactly computes the fanout** $F_m$ (p. 9) with control $c$ and targets $t_1,\dots,t_m$ if $C|b\rangle_c|x\rangle_t|0\cdots0\rangle=|b\rangle_c|x\oplus b^m\rangle_t|0\cdots0\rangle$ for all $b,x$.
--   * $|\psi\rangle|b\rangle$ on $n+1$ qubits has the flag $b$ on the last qubit.
--
--   **Formalization Note** `GeoQAC.QACCircuit` uses generalized CZ gates between layers of arbitrary one-qubit unitaries; a generalized Toffoli is a CZ conjugated by Hadamards on its target, so the gate set is the paper's and depth differs by a constant factor. With the depth fixed, a bound on qubits bounds the gates by $(2d+1)\cdot$qubits, so polynomially many qubits is polynomial size.
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, §2, pp. 9–10; Theorems 20–21, p. 16

import Mathlib
import Definitions.hex_54.hex_c4.Def_GeoQAC_QACCircuit
import Definitions.hex_5d.hex_e3.Def_GeoQAC_ComputesExactly
import Definitions.hex_08.hex_61.Def_GeoQAC_Supplement_ComputesWithProb
import Definitions.hex_4a.hex_15.Def_GeoQAC_Supplement_gateCount

/-!
# Measurement probabilities, input placements, size, `EQAC⁰` and exact fanout

Grier, Morris, Wu, arXiv:2601.03243v1, §2, pp. 9–10: "The size of `C` is the total number of
gates in `C` and qubits that `C` operates on." "We say `C` decides `f` with `a` ancillas and `ε` error
if for every `x ∈ {0,1}^n`, the last qubit of `C|x⟩|0^a⟩|0⟩` measures, in the computational basis,
to `|f(x)⟩` with probability at least `1 − ε`. In addition, we say it has completeness `c` if for
every `x ∈ f^{-1}(1)`, the last qubit measures to `|1⟩` with probability at least `c`; and has
soundness `s` if for every `x ∈ f^{-1}(0)`, the last qubit measures to `|1⟩` with probability at most
`s`. If `C` decides `f` with zero error, then we say `C` exactly decides `f`." p. 10: "EQAC⁰ is the
set of languages that can be exactly decided by constant-depth polynomial-size QAC circuits."
p. 9: "The quantum fanout gate `F_n` … `|b⟩|x_1, …, x_n⟩ → |b⟩|x_1 ⊕ b, …, x_n ⊕ b⟩`." Theorems 20,
21 (p. 16): "given `m` identical copies of `n`-bit string `x`", "taking input `|x, x, …, x⟩`".

**Formalization Note.**
* Circuits are the published `GeoQAC.QACCircuit` (generalized CZ layers between layers of arbitrary
  one-qubit unitaries; a generalized Toffoli is a CZ conjugated by Hadamards on its target, so the
  gate set is the paper's and depth changes by a constant factor only).
* `probOut M out v b` is the Born probability that measuring qubit `out` of `M v` in the
  computational basis gives `b`, for any matrix `M` and vector `v` (for a unitary `M` and a unit
  vector `v` it is a probability). `acceptProbVec C out v` is the probability of outcome `1`.
* Inputs indexed by any finite type `ι` sit at an injective placement `inp : ι ↪ V`; `inConfig inp x`
  is the basis configuration with `x` on the inputs and `0` on every other qubit (the paper's
  `|x⟩|0^a⟩|0⟩`, with the qubits in any order). `m` identical copies of `x ∈ {0,1}^n` are the input
  `fun (j, i) => x i` on `ι = Fin m × Fin n`, `copies x`.
* `acceptProb C inp out x` is the acceptance probability on input `x` with `|0⟩` ancillas.
* `qacSize C` = qubits + gates (published `GeoQAC.Supplement.gateCount`: CZ supports and
  non-identity one-qubit gates).
* `InEQAC0` (p. 10): constant depth `d`, at most `k(n+1)^k` qubits, exact computation (published
  `GeoQAC.ComputesExactly`, garbage allowed) from `|0⟩` ancillas. With `d` fixed the qubit bound
  bounds the gates (at most `(2d+1)·q`). The bounded-error class `BQAC⁰` is the published
  `GeoQAC.Supplement.InQAC0` (success `≥ 2/3`, the same model).
* `withFlag ψ b` is `|ψ⟩|b⟩` on `n + 1` qubits, the flag `b` on the last qubit `Fin.last n`.
* `IsExactFanout C ctl tg`: `C` maps `|b⟩_ctl |x⟩_tg |0⟩_rest` to `|b⟩_ctl |x ⊕ b^m⟩_tg |0⟩_rest` for every
  `b, x` (exact, ancillas restored, no phase).
-/

namespace QACTC0

open GeoQAC GeoQAC.Supplement Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The probability that measuring qubit `out` of `M v` in the computational basis gives `b`. -/
noncomputable def probOut (M : Matrix (V → Bool) (V → Bool) ℂ) (out : V) (v : (V → Bool) → ℂ)
    (b : Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : V → Bool => y out = b), ‖(M *ᵥ v) y‖ ^ 2

/-- The probability that the circuit `C` applied to the vector `v` outputs `1` on qubit `out`. -/
noncomputable def acceptProbVec {d : ℕ} (C : QACCircuit V d) (out : V) (v : (V → Bool) → ℂ) : ℝ :=
  probOut C.matrix out v true

/-- The basis configuration with `x` on the input qubits `inp` and `0` on every other qubit. -/
noncomputable def inConfig {ι : Type} [Fintype ι] (inp : ι ↪ V) (x : ι → Bool) : V → Bool :=
  fun v => by
    classical
    exact if h : ∃ i, inp i = v then x h.choose else false

/-- The input state `|x⟩|0…0⟩` with inputs at `inp`. -/
noncomputable def inState {ι : Type} [Fintype ι] (inp : ι ↪ V) (x : ι → Bool) :
    (V → Bool) → ℂ :=
  basisVec (inConfig inp x)

/-- The probability that `C` outputs `1` on qubit `out`, on input `x` at `inp` with `|0⟩`
ancillas. -/
noncomputable def acceptProb {d : ℕ} {ι : Type} [Fintype ι] (C : QACCircuit V d) (inp : ι ↪ V)
    (out : V) (x : ι → Bool) : ℝ :=
  acceptProbVec C out (inState inp x)

/-- The probability that `C` outputs the bit `b` on qubit `out`, on input `x` at `inp` with `|0⟩`
ancillas. -/
noncomputable def outputProb {d : ℕ} {ι : Type} [Fintype ι] (C : QACCircuit V d) (inp : ι ↪ V)
    (out : V) (x : ι → Bool) (b : Bool) : ℝ :=
  probOut C.matrix out (inState inp x) b

/-- `m` identical copies `x, x, …, x` of `x ∈ {0,1}^n`, as an input on `Fin m × Fin n`. -/
def copies {n : ℕ} (m : ℕ) (x : Fin n → Bool) : Fin m × Fin n → Bool :=
  fun p => x p.2

/-- `m` arbitrary blocks `X 0, …, X (m−1) ∈ {0,1}^n`, as an input on `Fin m × Fin n`. -/
def blocks {n m : ℕ} (X : Fin m → Fin n → Bool) : Fin m × Fin n → Bool :=
  fun p => X p.1 p.2

/-- The size of a QAC circuit (p. 9): qubits plus gates. -/
noncomputable def qacSize {d : ℕ} (C : QACCircuit V d) : ℕ :=
  Fintype.card V + gateCount C

/-- `L ∈ EQAC⁰` (p. 10): exactly decided by constant-depth QAC circuits on polynomially many qubits
from `|0⟩` ancillas. -/
def InEQAC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d k : ℕ, ∀ n : ℕ, ∃ (q : ℕ) (C : QACCircuit (Fin q) d) (inp : Fin n ↪ Fin q) (out : Fin q),
    q ≤ k * (n + 1) ^ k ∧ ComputesExactly C inp (fun _ => ket0) out (L n)

/-- The configuration with `b` on the control `ctl`, `x` on the targets `tg`, `0` elsewhere. -/
noncomputable def fanConfig {m : ℕ} (ctl : V) (tg : Fin m ↪ V) (b : Bool) (x : Fin m → Bool) :
    V → Bool :=
  fun v => by
    classical
    exact if v = ctl then b else if h : ∃ j, tg j = v then x h.choose else false

/-- `C` exactly computes the fanout `F_m` (p. 9) with control `ctl`, targets `tg` and clean `|0⟩`
ancillas: `C|b, x, 0⟩ = |b, x ⊕ b^m, 0⟩` for all `b, x`. -/
def IsExactFanout {d m : ℕ} (C : QACCircuit V d) (ctl : V) (tg : Fin m ↪ V) : Prop :=
  (∀ j, tg j ≠ ctl) ∧
  ∀ (b : Bool) (x : Fin m → Bool),
    C.matrix *ᵥ basisVec (fanConfig ctl tg b x) =
      basisVec (fanConfig ctl tg b (fun j => xor (x j) b))

/-- `|ψ⟩|b⟩`: the `n`-qubit vector `ψ` on the first `n` qubits and `|b⟩` on the last (flag) qubit
(Theorem 7, p. 11). -/
noncomputable def withFlag {n : ℕ} (ψ : (Fin n → Bool) → ℂ) (b : Bool) :
    (Fin (n + 1) → Bool) → ℂ :=
  fun y => if y (Fin.last n) = b then ψ (fun i => y i.castSucc) else 0

end QACTC0


