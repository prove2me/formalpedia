-- Prove2me | Definitions.hex_02.hex_16.Def_SparseTCount_RejectionSampling
-- name    : SparseTCount_RejectionSampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:33.97848+00:00
-- url     : https://prove2.me/theorems/0216dee5-2b55-51d8-ab80-3c97324c5649
-- title:
--   Quantum rejection sampling: $|\pi^\xi\rangle$, $|\epsilon^\xi\rangle$, the postselection subroutine and the black-box oracle
-- statement:
--   Labels $k$ are $\ell$-bit strings. Let $\pi\ge0$ be an amplitude vector on the labels with $\|\pi\|_2=1$ and let $|\xi_k\rangle$ be unknown states on an $r$-qubit register.
--
--   1. $|\pi^\xi\rangle=\sum_k\pi_k|\xi_k\rangle|k\rangle$; for a vector $0\le\epsilon_k\le\pi_k$, $\epsilon\ne0$, the target is $|\epsilon^\xi\rangle=\frac1{\|\epsilon\|_2}\sum_k\epsilon_k|\xi_k\rangle|k\rangle$ (p. 33).
--   2. The **black box** is any unitary $U$ on $q=r+\ell+w$ qubits (workspace included) with $U|0^q\rangle=|\pi^\xi\rangle|0^w\rangle$.
--   3. A **postselection subroutine** is a unitary Clifford+T circuit $P$ on the label register and $b$ fresh ancillas, applied to $|\pi^\xi\rangle|0^b\rangle$ (the unknown register untouched), followed by postselecting the ancillas on $|0^b\rangle$; its unnormalized output is $(I\otimes\langle0^b|)(I\otimes P)(|\pi^\xi\rangle|0^b\rangle)$.
--   4. An **oracle circuit** interleaves Clifford+T gates with calls to $U$ or $U^\dagger$ (possibly controlled); its T count counts only the $T$ gates.
--
--   These objects carry Theorem 4.13.
--
--   **Formalization Note** A label set $[N]$ is embedded in $\{0,1\}^\ell$ with zero amplitude on unused labels. Postselection on any fixed basis string reduces to $|0^b\rangle$ by $X$ gates.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Section 4.3 (pp. 33–35)

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms ConstOverheadCompile.Main.Supplement

/-!
# Quantum rejection sampling with a black-box preparation (arXiv:2607.28260v2, §4.3, pp. 33–35)

Labels `k` are `ℓ`-bit strings (a label set `[N]` is padded to `2^ℓ` labels with zero amplitude).
The unknown states `|ξ_k⟩` live on an `r`-qubit register written first; the state
`|π_ξ⟩ = Σ_k π_k |ξ_k⟩|k⟩` lives on `r + ℓ` qubits.
-/

/-- The address part `k` and the unknown-state part `z` of a basis state `|z⟩|k⟩` on `r + ℓ`
wires. -/
def labelOf {r ℓ : ℕ} (y : Qubits (r + ℓ)) : Qubits ℓ := fun i => y (Fin.natAdd r i)

/-- The unknown-register part `z` of a basis state `|z⟩|k⟩` on `r + ℓ` wires. -/
def xiPart {r ℓ : ℕ} (y : Qubits (r + ℓ)) : Qubits r := fun i => y (Fin.castAdd ℓ i)

/-- The (unnormalized) state `Σ_k c_k |ξ_k⟩|k⟩` on `r + ℓ` qubits for real amplitudes `c`. -/
def ampState {r ℓ : ℕ} (c : Qubits ℓ → ℝ) (ξ : Qubits ℓ → Qubits r → ℂ) : Qubits (r + ℓ) → ℂ :=
  fun y => (c (labelOf y) : ℂ) * ξ (labelOf y) (xiPart y)

/-- The Euclidean norm `‖c‖₂` of a real amplitude vector. -/
noncomputable def rnorm {ι : Type} [Fintype ι] (c : ι → ℝ) : ℝ := Real.sqrt (∑ i, c i ^ 2)

/-- The target `|ϵ_ξ⟩ = (1/‖ϵ‖₂) Σ_k ϵ_k |ξ_k⟩|k⟩` (p. 33). -/
noncomputable def epsState {r ℓ : ℕ} (ϵ : Qubits ℓ → ℝ) (ξ : Qubits ℓ → Qubits r → ℂ) :
    Qubits (r + ℓ) → ℂ :=
  normalize (ampState ϵ ξ)

/-- The postselection subroutine (p. 34): a unitary Clifford+T circuit `P` on the label register
and `b` fresh ancillas, applied to `|π_ξ⟩|0^b⟩` (the unknown register is not touched), followed by
postselection of the `b` ancillas on `|0^b⟩`. The result is the unnormalized vector
`(I ⊗ ⟨0^b|)(I_ξ ⊗ P)(|π_ξ⟩|0^b⟩)` on `r + ℓ` qubits. -/
noncomputable def postselOut {r ℓ b : ℕ} (P : UCircuit (ℓ + b)) (π : Qubits ℓ → ℝ)
    (ξ : Qubits ℓ → Qubits r → ℂ) : Qubits (r + ℓ) → ℂ :=
  fun y => ∑ k : Qubits ℓ, (π k : ℂ) * ξ k (xiPart y) *
    P.unitary (Fin.append (labelOf y) (zeros b)) (Fin.append k (zeros b))

/-- The black box (p. 33): a unitary `U` on `q = r + ℓ + w` qubits (`w` its workspace) with
`U |0^q⟩ = |π_ξ⟩|0^w⟩`. Its action on other inputs is arbitrary. -/
def IsPrepOracle {r ℓ w : ℕ} (U : Matrix (Qubits (r + ℓ + w)) (Qubits (r + ℓ + w)) ℂ)
    (π : Qubits ℓ → ℝ) (ξ : Qubits ℓ → Qubits r → ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qubits (r + ℓ + w)) ℂ ∧
    ∀ y, U y (zeros (r + ℓ + w)) = padZero w (ampState π ξ) y

open Classical in
/-- The T count of an oracle circuit: the number of its gate steps that are `T` gates (oracle
calls are not counted). -/
noncomputable def oracleTCount {k q : ℕ} {ar : Fin k → ℕ} (c : OracleCircuit CliffordTS ar q) : ℕ :=
  c.countP fun st => match st with
    | .gate g => decide (g.gate = tGate)
    | .query _ _ _ _ _ => false

end SparseTCount


