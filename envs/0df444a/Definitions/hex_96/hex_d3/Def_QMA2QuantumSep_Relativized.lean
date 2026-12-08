-- Prove2me | Definitions.hex_96.hex_d3.Def_QMA2QuantumSep_Relativized
-- name    : QMA2QuantumSep_Relativized
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:15.630658+00:00
-- url     : https://prove2.me/theorems/96d38476-b0ec-538b-8c59-64dbc469c519
-- title:
--   Unitary oracles, oracle quantum circuits and the relativized classes $\mathsf{QMA}^U$, $\mathsf{QMA}(2)^U$
-- statement:
--   - A **unitary oracle** is $U=(U(n))_{n\ge1}$ with $U(n)$ a unitary on $2n+1$ qubits (one control qubit and two $n$-qubit registers, Appendix A).
--   - An **oracle quantum circuit** is a sequence of gates from the fixed finite universal gate set $\{H,S,T,X,\mathrm{CNOT}\}$ and of queries $U(r)$ or $U(r)^\dagger$, $r\ge1$, applied to any $2r+1$ distinct wires.
--   - A **QMA oracle verifier** is a polynomial-time uniform family: a classical polynomial-time algorithm, without oracle access, maps $1^n$ to the witness length $w(n)$, the number of ancillas, the output wire and the description of a circuit on $n+w(n)+(\text{ancillas})$ wires. On input $x$ and witness $|\psi\rangle$ the circuit runs on $|x\rangle|\psi\rangle|0\cdots0\rangle$ and accepts if the output wire reads $1$. A **QMA(2) oracle verifier** is the same with two witness registers receiving an unentangled witness $|\psi_1\rangle\otimes|\psi_2\rangle$.
--   - $\mathsf{QMA}^U$ is the class of languages $L\subseteq\{0,1\}^*$ with a QMA oracle verifier such that for $x\in L$ some witness is accepted with probability $\ge2/3$ and for $x\notin L$ every witness is accepted with probability $\le1/3$; $\mathsf{QMA}(2)^U$ is the same with QMA(2) oracle verifiers and product witnesses.
--
--   **Formalization Note** Strings, polynomial-time computability, $1^n$, the self-delimiting codes and the gate set are the published `QAlgorithms.Complexity` layer. Descriptions list every gate and write numbers in unary, so a polynomial-time generator also bounds the witness length and the circuit size by a polynomial. Witnesses are normalized pure states; by convexity mixed witnesses give the same thresholds. The component $U(0)$ exists in the Lean type but no instruction can query it.
-- source:
--   Bostanci et al., arXiv:2609.02865v1, §3, p. 9; Theorem 5.1, p. 13; Appendix A, pp. 23–24

import Mathlib
import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity

set_option autoImplicit false

open Matrix QAlgorithms.Complexity

/-!
Unitary oracles `U = (U(n))_{n ≥ 1}` with `U(n)` on `2n + 1` qubits, oracle quantum circuits over a
fixed finite gate set, polynomial-time uniform QMA and QMA(2) oracle verifiers, and the relativized
classes `QMA^U`, `QMA(2)^U` of languages (arXiv:2609.02865v1, §3, p. 9: "standard definitions of QMA
and QMA(2); see, e.g., Watrous [Wat09]"; Theorem 5.1, p. 13; Appendix A, pp. 23–24).

Strings, polynomial-time computability, the unary input `1^n`, the self-delimiting codes `encNat`,
`encStr`, the Clifford+T gate set `{H, S, T, X, CNOT}` with its code `encInstr`, qubit amplitude
vectors `QState n` and normalized witnesses are the published `QAlgorithms.Complexity` layer.
-/

namespace QMA2QuantumSep

/-- A unitary oracle `U = (U(n))_n` (Appendix A, p. 23): `U(n)` is a unitary on `2n + 1` qubits
(one control qubit and two `n`-qubit registers). The component `U(0)` is never queried
(`OInstr.query` requires `n ≥ 1`), matching the paper's index set `n ≥ 1`. -/
def UOracle : Type := (n : ℕ) → ↥(Matrix.unitaryGroup (Bits (2 * n + 1)) ℂ)

/-- An instruction of an oracle quantum circuit on `m` wires: a gate of the fixed finite universal
gate set `{H, S, T, X, CNOT}`, or a query to the oracle component `U(r)`, `r ≥ 1`, (or to its inverse
`U(r)†` if `inv`) on the `2r + 1` distinct wires `ws` (in order). -/
inductive OInstr (m : ℕ) where
  | gate (g : Instr m)
  | query (r : ℕ) (hr : 1 ≤ r) (inv : Bool) (ws : Fin (2 * r + 1) → Fin m)
      (hws : Function.Injective ws)

/-- Apply the operator `M` on `k` qubits to the wires `ws` of an `m`-qubit amplitude vector:
`(Mψ)(y) = Σ_z M(y|_ws, z) ψ(y[ws ↦ z])`. -/
noncomputable def applyOn {m k : ℕ} (M : Matrix (Bits k) (Bits k) ℂ) (ws : Fin k → Fin m)
    (ψ : QState m) : QState m :=
  fun y => ∑ z : Bits k, M (y ∘ ws) z * ψ (Function.extend ws z y)

namespace OInstr

variable {m : ℕ}

/-- The action of an instruction relative to the oracle `U`. -/
noncomputable def apply (U : UOracle) : OInstr m → QState m → QState m
  | .gate g => g.apply
  | .query r _ inv ws _ => applyOn (if inv then ((U r : Matrix (Bits (2 * r + 1)) (Bits (2 * r + 1)) ℂ))ᴴ
      else (U r : Matrix (Bits (2 * r + 1)) (Bits (2 * r + 1)) ℂ)) ws

/-- The (prefix-free) binary code of an instruction: `0` and the gate code, or `1`, the component
`r`, the inverse flag and the `2r + 1` wires. -/
def enc : OInstr m → Str
  | .gate g => false :: encInstr g
  | .query r _ inv ws _ =>
      true :: (encNat r ++ [inv] ++ (List.ofFn fun j => encNat (ws j : ℕ)).flatten)

end OInstr

/-- An oracle quantum circuit on `m` wires: a list of instructions applied left to right. -/
abbrev OCirc (m : ℕ) := List (OInstr m)

/-- Running an oracle circuit relative to `U`. -/
noncomputable def runOCirc {m : ℕ} (U : UOracle) (c : OCirc m) (ψ : QState m) : QState m :=
  c.foldl (fun st g => g.apply U st) ψ

/-- The code of an oracle circuit: the length-prefixed list of instruction codes. -/
def encOCirc {m : ℕ} (c : OCirc m) : Str := encStr (c.map OInstr.enc)

/-- A QMA oracle verifier family: at input length `n`, `wit n` witness qubits, `anc n + 1`
ancilla qubits, a circuit on `n + (wit n + (anc n + 1))` wires (input, witness, ancillas) and an
output wire. -/
structure OQMAFamily where
  wit : ℕ → ℕ
  anc : ℕ → ℕ
  circ : (n : ℕ) → OCirc (n + (wit n + (anc n + 1)))
  out : (n : ℕ) → Fin (n + (wit n + (anc n + 1)))

namespace OQMAFamily

/-- Polynomial-time uniformity: a classical polynomial-time computable map (no oracle access) sends
`1^n` to the witness length, the ancilla count, the output wire and the circuit code at length `n`.
(Since the codes are in unary or list the gates, this also bounds the witness length and the circuit
size by a polynomial.) -/
def Uniform (F : OQMAFamily) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ,
    f (unary n) = encNat (F.wit n) ++ encNat (F.anc n) ++ encNat (F.out n : ℕ) ++ encOCirc (F.circ n)

/-- The input state `|x⟩|ψ⟩|0…0⟩`. -/
def inputState (F : OQMAFamily) (x : Str) (ψ : QState (F.wit x.length)) :
    QState (x.length + (F.wit x.length + (F.anc x.length + 1))) :=
  fun y =>
    if (∀ i : Fin x.length, y (Fin.castAdd _ i) = x.get i) ∧
       (∀ l : Fin (F.anc x.length + 1), y (Fin.natAdd _ (Fin.natAdd _ l)) = false)
    then ψ (fun j => y (Fin.natAdd _ (Fin.castAdd _ j)))
    else 0

/-- `Pr[V^U(x, ψ) accepts]`: the probability that measuring the output wire gives `1`. -/
noncomputable def accept (F : OQMAFamily) (U : UOracle) (x : Str) (ψ : QState (F.wit x.length)) :
    ℝ :=
  ∑ y, if y (F.out x.length) then ‖runOCirc U (F.circ x.length) (F.inputState x ψ) y‖ ^ 2 else 0

end OQMAFamily

/-- A QMA(2) oracle verifier family: at input length `n`, two witness registers of `wit₁ n` and
`wit₂ n` qubits, `anc n + 1` ancilla qubits, a circuit on `n + (wit₁ n + (wit₂ n + (anc n + 1)))`
wires and an output wire. -/
structure OQMA2Family where
  wit₁ : ℕ → ℕ
  wit₂ : ℕ → ℕ
  anc : ℕ → ℕ
  circ : (n : ℕ) → OCirc (n + (wit₁ n + (wit₂ n + (anc n + 1))))
  out : (n : ℕ) → Fin (n + (wit₁ n + (wit₂ n + (anc n + 1))))

namespace OQMA2Family

/-- Polynomial-time uniformity, as for `OQMAFamily.Uniform`. -/
def Uniform (F : OQMA2Family) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ,
    f (unary n) = encNat (F.wit₁ n) ++ encNat (F.wit₂ n) ++ encNat (F.anc n) ++
      encNat (F.out n : ℕ) ++ encOCirc (F.circ n)

/-- The input state `|x⟩|ψ₁⟩|ψ₂⟩|0…0⟩` with the unentangled witness `ψ₁ ⊗ ψ₂`. -/
def inputState (F : OQMA2Family) (x : Str) (ψ₁ : QState (F.wit₁ x.length))
    (ψ₂ : QState (F.wit₂ x.length)) :
    QState (x.length + (F.wit₁ x.length + (F.wit₂ x.length + (F.anc x.length + 1)))) :=
  fun y =>
    if (∀ i : Fin x.length, y (Fin.castAdd _ i) = x.get i) ∧
       (∀ l : Fin (F.anc x.length + 1), y (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ l))) = false)
    then ψ₁ (fun j => y (Fin.natAdd _ (Fin.castAdd _ j))) *
      ψ₂ (fun j => y (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j))))
    else 0

/-- `Pr[V^U(x, ψ₁ ⊗ ψ₂) accepts]`. -/
noncomputable def accept (F : OQMA2Family) (U : UOracle) (x : Str) (ψ₁ : QState (F.wit₁ x.length))
    (ψ₂ : QState (F.wit₂ x.length)) : ℝ :=
  ∑ y, if y (F.out x.length) then
    ‖runOCirc U (F.circ x.length) (F.inputState x ψ₁ ψ₂) y‖ ^ 2 else 0

end OQMA2Family

/-- `QMA^U`: the languages `L ⊆ {0,1}*` decided by a polynomial-time uniform QMA oracle verifier
with completeness `2/3` and soundness `1/3`: for `x ∈ L` some normalized witness is accepted with
probability `≥ 2/3`, for `x ∉ L` every normalized witness is accepted with probability `≤ 1/3`. -/
def QMAClass (U : UOracle) : Set (Set Str) :=
  {L | ∃ F : OQMAFamily, F.Uniform ∧ ∀ x : Str,
    (x ∈ L → ∃ ψ : QState (F.wit x.length), Normalized ψ ∧ (2 : ℝ) / 3 ≤ F.accept U x ψ) ∧
    (x ∉ L → ∀ ψ : QState (F.wit x.length), Normalized ψ → F.accept U x ψ ≤ (1 : ℝ) / 3)}

/-- `QMA(2)^U`: the same with two unentangled witnesses: for `x ∈ L` some product witness
`ψ₁ ⊗ ψ₂` is accepted with probability `≥ 2/3`, for `x ∉ L` every product witness is accepted with
probability `≤ 1/3`. -/
def QMA2Class (U : UOracle) : Set (Set Str) :=
  {L | ∃ F : OQMA2Family, F.Uniform ∧ ∀ x : Str,
    (x ∈ L → ∃ ψ₁ : QState (F.wit₁ x.length), ∃ ψ₂ : QState (F.wit₂ x.length),
      Normalized ψ₁ ∧ Normalized ψ₂ ∧ (2 : ℝ) / 3 ≤ F.accept U x ψ₁ ψ₂) ∧
    (x ∉ L → ∀ ψ₁ : QState (F.wit₁ x.length), ∀ ψ₂ : QState (F.wit₂ x.length),
      Normalized ψ₁ → Normalized ψ₂ → F.accept U x ψ₁ ψ₂ ≤ (1 : ℝ) / 3)}

end QMA2QuantumSep


