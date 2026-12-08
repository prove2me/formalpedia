-- Prove2me | Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
-- name    : RobustQAC0_Measure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:18.197484+00:00
-- url     : https://prove2.me/theorems/261a39a2-06e1-5ea0-94cb-c41c26d25024
-- title:
--   Running a circuit on $|xangle|0^aangle|0^\ell\rangle$, output-register measurement probabilities, exact decision of a Boolean function
-- statement:
--   A circuit with $N$ input qubits, $a$ ancillas and an $\ell$-qubit output register $Y$ acts on $N+a+\ell$ wires: the input first, then the ancillas, then $Y$. On input $x\in\{0,1\}^N$ it is applied to the basis state $|x\rangle|0^a\rangle|0^\ell\rangle$ and the register is measured in the computational basis. For a property $E$ of $\ell$-bit strings, `outProbE` is the probability (Born rule) that the outcome read on $Y$ satisfies $E$; `outProb` is the probability that $Y$ reads a given $y\in\{0,1\}^\ell$.
--
--   A circuit on $N+a+1$ qubits **exactly decides** $f:\{0,1\}^N\to\{0,1\}$ with $a$ ancillas (p. 7, error $0$) if for every $x$ the last qubit of $C|x\rangle|0^a\rangle|0\rangle$ measures to $f(x)$ with probability $1$.
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Section 2, p. 7; Appendices A-B, pp. 22-24

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# Running a circuit on a classical input and measuring an output register

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Section 2, p. 7 (deciding a
Boolean function) and Appendices A-B, pp. 22-24 (output registers).

The register of a circuit with `N` input qubits, `a` ancillas and an `ℓ`-qubit output register
`Y` has `N + a + ℓ` wires: input on wires `0, …, N − 1`, ancillas next, `Y` last. On input
`x ∈ {0,1}^N` the circuit is run on the basis state `|x⟩|0^a⟩|0^ℓ⟩` and the whole register is
measured in the computational basis; `outProbE a ℓ U x E` is the probability (Born rule) that
the outcome read on `Y` satisfies `E`, and `outProb a ℓ U x y` the probability that it equals `y`.
For `ℓ = 1` the output is the last qubit, as in "the last qubit of `C|x⟩|0^a⟩|0⟩` measures to
`|f(x)⟩`" (p. 7).
-/

namespace RobustQAC0

open QAlgorithms

/-- The input basis state `x 0^a 0^ℓ` on `N + a + ℓ` wires. -/
def inputBits {N : ℕ} (x : Qubits N) (a ℓ : ℕ) : Qubits (N + a + ℓ) :=
  Fin.append (Fin.append x (fun _ : Fin a => false)) (fun _ : Fin ℓ => false)

/-- The bits of a basis outcome on the output register `Y` (the last `ℓ` wires). -/
def readOut {N a ℓ : ℕ} (z : Qubits (N + a + ℓ)) : Qubits ℓ :=
  fun j => z (Fin.natAdd (N + a) j)

/-- The probability that, after running `U` on `|x⟩|0^a⟩|0^ℓ⟩` and measuring in the
computational basis, the outcome on the output register `Y` satisfies `E`. -/
noncomputable def outProbE {N : ℕ} (a ℓ : ℕ) (U : Matrix (Qubits (N + a + ℓ)) (Qubits (N + a + ℓ)) ℂ)
    (x : Qubits N) (E : Qubits ℓ → Prop) : ℝ := by
  classical
  exact probEvent (act U (ket (inputBits x a ℓ))) (fun z => E (readOut z))

/-- The probability that the output register `Y` of `U|x⟩|0^a⟩|0^ℓ⟩` measures to `y`. -/
noncomputable def outProb {N : ℕ} (a ℓ : ℕ) (U : Matrix (Qubits (N + a + ℓ)) (Qubits (N + a + ℓ)) ℂ)
    (x : Qubits N) (y : Qubits ℓ) : ℝ :=
  outProbE a ℓ U x (fun z => z = y)

/-- The circuit (unitary) `U` on `N + a + 1` qubits **exactly decides** `f : {0,1}^N → {0,1}`
with `a` ancillas (p. 7, error `0`): for every `x`, the last qubit of `U|x⟩|0^a⟩|0⟩` measures to
`f(x)` with probability `1`. -/
def ExactlyDecides {N : ℕ} (a : ℕ) (U : Matrix (Qubits (N + a + 1)) (Qubits (N + a + 1)) ℂ)
    (f : Qubits N → Bool) : Prop :=
  ∀ x : Qubits N, outProb a 1 U x (fun _ => f x) = 1

/-! ### Sanity checks -/

example : inputBits (![true, false] : Qubits 2) 1 1 = ![true, false, false, false] := by decide

example : readOut (N := 1) (a := 1) (ℓ := 2) (![true, false, true, false] : Qubits 4) =
    ![true, false] := by decide

end RobustQAC0


