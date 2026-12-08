-- Prove2me | Definitions.hex_93.hex_43.Def_RobustQAC0_Approx
-- name    : RobustQAC0_Approx
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:14.813813+00:00
-- url     : https://prove2.me/theorems/934362a9-8650-5de9-878f-11afb07dae75
-- title:
--   Definition 5 (approximation with ancillas) and the real reflection $U_\theta=\cos\theta\,Z+\sin\theta\,X$ (Eq. (1))
-- statement:
--   Split a register of $a+n$ qubits as $a$ ancillas (wires $0,\dots,a-1$) followed by $n$ data qubits, and write $|0^a\rangle|\psi\rangle$ for the vector that is $\psi$ on the data qubits and $|0^a\rangle$ on the ancillas.
--
--   **Definition 5.** An operator $C$ on $a+n$ qubits approximates the $n$-qubit unitary $U$ to error $\varepsilon$ if
--   $$\big\|C|0^a\rangle|\psi\rangle-|0^a\rangle U|\psi\rangle\big\|\le\varepsilon$$
--   for every $n$-qubit state $|\psi\rangle$ (unit vector). There is no global-phase freedom, and the ancillas must be returned to $|0^a\rangle$.
--
--   **Eq. (1).** For $\theta\in\mathbb R$,
--   $$U_\theta=\begin{pmatrix}\cos\theta&\sin\theta\\ \sin\theta&-\cos\theta\end{pmatrix}=\cos\theta\,Z+\sin\theta\,X .$$
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Definition 5, p. 8; Eq. (1), p. 9

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# Approximation with ancillas (Definition 5) and the real reflection `U_θ` (Eq. (1))

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Definition 5, p. 8, and
Eq. (1), p. 9.

* A register of `a + n` qubits is split as `a` ancillas (wires `0, …, a − 1`) followed by the
  `n` data qubits (wires `a, …, a + n − 1`), matching the paper's `|0^a⟩|ψ⟩`.
* `zeroPad a ψ` is the vector `|0^a⟩ ⊗ |ψ⟩`.
* Definition 5: a circuit `C` on `n + a` qubits approximates the `n`-qubit unitary `U` to error
  `ε` if `‖C|0^a⟩|ψ⟩ − |0^a⟩U|ψ⟩‖ ≤ ε` for every `n`-qubit state `|ψ⟩` (unit vector). There is
  no global-phase freedom, and the ancillas must be returned to `|0^a⟩`.
* `U_θ = [[cos θ, sin θ], [sin θ, −cos θ]] = cos θ Z + sin θ X` (Eq. (1)), as a one-qubit matrix
  (row/column `false` is `|0⟩`).
-/

namespace RobustQAC0

open QAlgorithms

/-- The vector `|0^a⟩ ⊗ |ψ⟩` on `a + n` qubits: ancillas on wires `0, …, a − 1`, data on wires
`a, …, a + n − 1`. -/
noncomputable def zeroPad (a : ℕ) {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    EuclideanSpace ℂ (Qubits (a + n)) :=
  WithLp.toLp 2 fun z =>
    if ∀ i : Fin a, z (Fin.castAdd n i) = false then ψ (fun j => z (Fin.natAdd a j)) else 0

/-- **Definition 5** (approximation with ancillas, p. 8). The operator `C` on `a + n` qubits
(`a` ancillas first) approximates the `n`-qubit operator `U` to error `ε` if
`‖C|0^a⟩|ψ⟩ − |0^a⟩U|ψ⟩‖ ≤ ε` for every `n`-qubit state `ψ` (`‖ψ‖ = 1`). -/
def ApproximatesWithAncillas (a : ℕ) {n : ℕ} (C : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (ε : ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (Qubits n), ‖ψ‖ = 1 →
    ‖act C (zeroPad a ψ) - zeroPad a (act U ψ)‖ ≤ ε

/-- **Eq. (1)** (p. 9): `U_θ = [[cos θ, sin θ], [sin θ, −cos θ]] = cos θ Z + sin θ X`, as a
one-qubit matrix indexed by `Qubits 1` (index `false` is `|0⟩`). -/
noncomputable def uTheta (θ : ℝ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun y z =>
    if y 0 = z 0 then (if y 0 then -(Real.cos θ : ℂ) else (Real.cos θ : ℂ)) else (Real.sin θ : ℂ)

/-! ### Sanity checks -/

/-- `U_0 = Z`: the `|1⟩⟨1|` entry of `U_0` is `−1`. -/
example : uTheta 0 (fun _ => true) (fun _ => true) = -1 := by
  simp [uTheta]

/-- The off-diagonal entries of `U_θ` are `sin θ`. -/
example (θ : ℝ) : uTheta θ (fun _ => false) (fun _ => true) = (Real.sin θ : ℂ) := by
  simp [uTheta]

/-- With no ancillas, `zeroPad 0 ψ` has the same coordinates as `ψ` (up to `0 + n = n`). -/
example {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) (z : Qubits (0 + n)) :
    zeroPad 0 ψ z = ψ (fun j => z (Fin.natAdd 0 j)) := by
  simp [zeroPad]

end RobustQAC0


