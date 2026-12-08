-- Prove2me | Definitions.hex_2d.hex_97.Def_AntiSymCheap_CliffordT
-- name    : AntiSymCheap_CliffordT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:30.929843+00:00
-- url     : https://prove2.me/theorems/2d974188-59ed-522a-afc6-fc009acc68ac
-- title:
--   Clifford+T implementations of Algorithms 4-6: qudit encoding, decoded outputs and T-count
-- statement:
--   A Clifford+T implementation is a published adaptive circuit over $\{H,S,\mathrm{CNOT},T\}$, with intermediate measurements, classical feed-forward and randomness from measured $|+\rangle$ states. Its T-count is the maximum over branches of the number of $T$ gates.
--
--   - Each qudit is encoded in $\lceil\log_2 d\rceil$ qubits by binary expansion, and $a$ ancilla qubits start in $|0\rangle$.
--   - At the end the ancillas are measured, and a classical decoder turns the outcome into the label.
--   - The decoded $n$-qudit output is $V^\dagger(\cdot)V$, with $V$ the encoding isometry. The weight that leaves the code space is counted as error.
--
--   The predicates state the accuracy guarantees of Eqs. (73), (79) and (94) for the implementation, and `tBound` is $C\,n^2d\log(d)\log^2(nd/\delta)$, natural logs.
--
--   **Formalization Note** This is the cost model of the proof of Theorem 14: $O(\log d)$ T gates per controlled-SWAP and $O(\log 1/\eta)$ per synthesized rotation. Clifford gates, measurements and classical post-processing are free.
-- source:
--   arXiv:2610.06737v1, proof of Theorem 14, p. 22, Eq. (78); Theorems 14-16, pp. 21, 23, 25

import Mathlib
import Definitions.hex_87.hex_62.Def_AntiSymCheap_SchurSampling
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

/-!
# Clifford+T implementations of Algorithms 4-6 and their T-count

arXiv:2610.06737v1, Theorem 14's proof (p. 22, "To convert to a T-count …", Eq. (78)) and
Theorems 14-16 (pp. 21, 23, 25).

A Clifford+T implementation is a published adaptive circuit (`ConstOverheadCompile.Main.
AdaptiveCircuit`: gates, intermediate computational-basis measurements, classical feed-forward
by branching; random bits are measured `|+⟩` states) over the gate set `{H, S, CNOT, T}`
(`CliffordTS`). Its T-count is the published worst-case count `maxCountIn {T}` over all
branches. Each qudit is encoded in `m = ⌈log₂ d⌉` qubits by the binary expansion of its label;
data wires come first (qudit `i`, bit `b` on wire `m·i + b`), followed by `a` ancilla wires
initialized to `|0⟩`. At the end the ancilla wires are measured in the computational basis and
a classical decoder `lab` turns the outcome into the output label.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-- The number of qubits per qudit, `⌈log₂ d⌉`. -/
def qubitsPerQudit (d : ℕ) : ℕ := Nat.clog 2 d

/-- The binary encoding of the qudit label `x` (bit `b` of `x`). -/
def quditBits (d : ℕ) (x : Fin d) : Qubits (qubitsPerQudit d) := fun b => x.val.testBit b.val

/-- The encoding of a basis label of `n` qudits on `n·m` data qubits. -/
def dataBits (d n : ℕ) (x : Cfg d n) : Qubits (n * qubitsPerQudit d) :=
  fun w => quditBits d (x (finProdFinEquiv.symm w).1) (finProdFinEquiv.symm w).2

/-- The encoding isometry `V : (ℂ^d)^{⊗n} → (ℂ^2)^{⊗nm}`, `|x⟩ ↦ |bits(x)⟩`. -/
def encIso (d n : ℕ) : Matrix (Qubits (n * qubitsPerQudit d)) (Cfg d n) ℂ :=
  Matrix.of fun y x => if y = dataBits d n x then 1 else 0

/-- The circuit input: the encoded state `V ρ V†` on the data wires and `|0^a⟩` on the `a`
ancilla wires. -/
def circInput {d n : ℕ} (a : ℕ) (ρ : Op d n) :
    Matrix (Qubits (n * qubitsPerQudit d + a)) (Qubits (n * qubitsPerQudit d + a)) ℂ :=
  Matrix.of fun x y =>
    if (∀ j : Fin a, x (Fin.natAdd _ j) = false) ∧ (∀ j : Fin a, y (Fin.natAdd _ j) = false) then
      (encIso d n * ρ * (encIso d n)ᴴ) (fun i => x (Fin.castAdd a i)) (fun i => y (Fin.castAdd a i))
    else 0

/-- The unnormalized state of the data wires jointly with the final ancilla measurement outcome
`z`, after running the adaptive circuit `A` (summed over its branches) on `circInput a ρ`. -/
def circDataOut {d n a : ℕ} (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a))
    (ρ : Op d n) (z : Qubits a) :
    Matrix (Qubits (n * qubitsPerQudit d)) (Qubits (n * qubitsPerQudit d)) ℂ :=
  Matrix.of fun y y' => ((A.krausList.map fun K => K * circInput a ρ * Kᴴ).sum)
    (Fin.append y z) (Fin.append y' z)

/-- The T-count of an adaptive Clifford+T circuit: the maximum over its branches of the number
of `T` gates (published `maxCountIn`). -/
def tCount {N : ℕ} (A : AdaptiveCircuit CliffordTS N) : ℕ :=
  AdaptiveCircuit.maxCountIn {tGate} A

/-- The probability that the circuit implementation outputs the label `L`. -/
def circLabelProb {d n a : ℕ} (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a))
    (lab : Qubits a → List ℕ) (ρ : Op d n) (L : List ℕ) : ℝ :=
  ∑ z : Qubits a, if lab z = L then (circDataOut A ρ z).trace.re else 0

/-- Weight that leaves the qudit code space (`Tr X − Tr V†XV` summed over outcomes); it is
counted as error in the accuracy guarantees below. -/
def circLeak {d n a : ℕ} (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a))
    (ρ : Op d n) : ℝ :=
  ∑ z : Qubits a, ((circDataOut A ρ z).trace.re -
    ((encIso d n)ᴴ * circDataOut A ρ z * encIso d n).trace.re)

/-- The decoded `n`-qudit output jointly with the label `L`. -/
def circQuditOut {d n a : ℕ} (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a))
    (lab : Qubits a → List ℕ) (ρ : Op d n) (L : List ℕ) : Op d n :=
  ∑ z : Qubits a, if lab z = L then (encIso d n)ᴴ * circDataOut A ρ z * encIso d n else 0

open Classical in
/-- The decoded weight on labels that are not column-length lists of partitions `λ ⊢_d n`. -/
def circStray {d n a : ℕ} (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a))
    (lab : Qubits a → List ℕ) (ρ : Op d n) : ℝ :=
  ∑ z : Qubits a, if IsShapeLabel d n (lab z) then 0 else
    ((encIso d n)ᴴ * circDataOut A ρ z * encIso d n).trace.re

/-- Weak Schur sampling with accuracy `δ` (Eq. (73)): on every `n`-qudit density matrix `ρ`
the output distribution `p` satisfies `Σ_{λ ⊢ n} |p_λ − Tr[Π_λ ρ]| ≤ δ`, the sum over **all**
partitions of `n`: the partitions `λ ⊢_d n` (at most `d` rows) with the published isotypic
projector, and the partitions with more than `d` rows (`Partition n n` with `λ'_1 > d`), for
which `Π_λ = 0` on `(ℂ^d)^{⊗n}`, so their term is `|p_λ|`. -/
def IsWeakSchurSampler (d n : ℕ) (δ : ℝ) (p : Op d n → List ℕ → ℝ) : Prop :=
  ∀ ρ : Op d n, IsDensityMatrix ρ →
    (∑ μ : Partition d n, |p ρ (colList μ.val) - effectProb (isotypicProjector μ) ρ|) +
      (∑ μ : Partition n n, if d < μ.val.colLen 0 then |p ρ (colList μ.val)| else 0) ≤ δ

/-- The T-count clause of Theorem 14: `A` with decoder `lab` is a Clifford+T weak Schur sampler
with accuracy `δ`. -/
def IsCliffordTWeakSchur (d n : ℕ) (δ : ℝ) {a : ℕ}
    (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a)) (lab : Qubits a → List ℕ) :
    Prop :=
  IsWeakSchurSampler d n δ (fun ρ L => circLabelProb A lab ρ L)

/-- The T-count clause of Theorem 15: `A` with decoder `lab` is a Clifford+T unitary Schur
sampler with accuracy `δ` (Eq. (79)): for every density `ρ` on `ℂ^d`, the trace norm of
`σ − Σ_λ ρ[λ] ⊗ |λ⟩⟨λ|` (blocks with a partition label, blocks with any other label, and the
weight outside the code space) is at most `δ`. -/
def IsCliffordTUnitarySchur (d n : ℕ) (δ : ℝ) {a : ℕ}
    (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a)) (lab : Qubits a → List ℕ) :
    Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
    (∑ μ : Partition d n,
        traceNorm (circQuditOut A lab (tensorPow ρ n) (colList μ.val) - rhoBracket ρ μ)) +
      circStray A lab (tensorPow ρ n) + circLeak A (tensorPow ρ n) ≤ δ

/-- The T-count clause of Theorem 16: `A` is a Clifford+T purity amplifier with accuracy `δ`
(Eq. (94)): its output qudit (data qudit `0`) satisfies `‖ρ' − ρ_opt‖₁ + (weight outside the
code space) ≤ δ` for every density `ρ` on `ℂ^d`. -/
def IsCliffordTPurifier (d n : ℕ) (δ : ℝ) {a : ℕ}
    (A : AdaptiveCircuit CliffordTS (n * qubitsPerQudit d + a)) (hn : 0 < n) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
    traceNorm ((∑ z : Qubits a, keepQudit (⟨0, hn⟩ : Fin n)
        ((encIso d n)ᴴ * circDataOut A (tensorPow ρ n) z * encIso d n)) - rhoOpt (n := n) ρ) +
      circLeak A (tensorPow ρ n) ≤ δ

/-- The T-count bound `C · n² d log(d) log²(nd/δ)` (natural logarithms). -/
def tBound (C : ℝ) (d n : ℕ) (δ : ℝ) : ℝ :=
  C * (n : ℝ) ^ 2 * d * Real.log d * Real.log ((n : ℝ) * d / δ) ^ 2

end AntiSymCheap


