-- Prove2me | Definitions.hex_c6.hex_2f.Def_LocalInfoDeficit_Bell
-- name    : LocalInfoDeficit_Bell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:35.885403+00:00
-- url     : https://prove2.me/theorems/c62f195f-0986-5229-b574-b0442ad3b41e
-- title:
--   Bell states, Bell mixtures, the two-qubit configuration, binary entropy and the state (50)
-- statement:
--   The **Bell states** are $\phi^\pm=(|00\rangle\pm|11\rangle)/\sqrt2$ and $\psi^\pm=(|01\rangle\pm|10\rangle)/\sqrt2$, with Alice holding the first qubit. A **Bell mixture** (Bell-diagonal state) is $\rho_{Bm}=p_1P_{\phi^+}+p_2P_{\phi^-}+p_3P_{\psi^+}+p_4P_{\psi^-}$ with $p$ a probability vector (eq. (63)).
--
--   The two-qubit configuration has two parties and two subsystems of dimension $2$, party $j$ holding qubit $j$. The binary entropy is $H(x)=-x\log_2x-(1-x)\log_2(1-x)$.
--
--   The state (50) is $\rho=\tfrac14|00\rangle\langle00|+\tfrac14|11\rangle\langle11|+\tfrac12|\psi^-\rangle\langle\psi^-|$, with eigenkets $|00\rangle,|11\rangle,|\psi^-\rangle$.
--
--   **Formalization Note** $\psi^-=(|01\rangle-|10\rangle)/\sqrt2$ as in Section IX. Eq. (16) prints the singlet as $(|00\rangle-|11\rangle)/\sqrt2$, which would not be orthogonal to $|00\rangle$, so it cannot be the $\psi^-$ of (50).
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section IX, eq. (63), p. 22; eq. (50), p. 18

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config

open Matrix

namespace LocalInfoDeficit

/-!
# Bell states, Bell mixtures and the two-qubit configuration

arXiv:quant-ph/0410090v1, Section IX, eq. (63) (p. 22) and eq. (50) (p. 18).

* `bellAmp i a b`: the amplitudes of the Bell states
  `φ± = (|00⟩ ± |11⟩)/√2` (`i = 0, 1`) and `ψ± = (|01⟩ ± |10⟩)/√2` (`i = 2, 3`), qubit `a` Alice's
  and qubit `b` Bob's.
* `bellMix p = p₀ P_{φ+} + p₁ P_{φ−} + p₂ P_{ψ+} + p₃ P_{ψ−}` on `Fin 2 × Fin 2` (eq. (63)); a
  *Bell-diagonal* state is such a mixture with `p` a probability vector.
* `twoQubits`: the configuration of two qubits, subsystem `j ∈ Fin 2` of dimension `2` held by
  party `j` (party `0` = Alice, `1` = Bob); `toTQ` moves an operator on `Fin 2 × Fin 2` to it.
* `binEnt2 x = −x log₂ x − (1 − x) log₂ (1 − x)`, the binary entropy `H(x)` of eq. (65).
* `ket50 = (|00⟩, |11⟩, |ψ−⟩)` and `rho50 = ¼|00⟩⟨00| + ¼|11⟩⟨11| + ½|ψ−⟩⟨ψ−|`, the state (50),
  with `ψ− = (|01⟩ − |10⟩)/√2` as in Section IX.
-/

/-- Amplitudes of the Bell states `φ+, φ−, ψ+, ψ−` (in this order). -/
noncomputable def bellAmp (i : Fin 4) (a b : Fin 2) : ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  match i with
  | 0 => if a = b then s else 0
  | 1 => if a = b then (if a = 0 then s else -s) else 0
  | 2 => if a ≠ b then s else 0
  | 3 => if a ≠ b then (if a = 0 then s else -s) else 0

/-- The Bell mixture `Σ_i p_i |β_i⟩⟨β_i|` (eq. (63)). -/
noncomputable def bellMix (p : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x y => ∑ i, (p i : ℂ) * bellAmp i x.1 x.2 * star (bellAmp i y.1 y.2)

/-- Dimensions of the two-qubit configuration. -/
def qubitDim : Fin 2 → ℕ := fun _ => 2

/-- An operator on `Fin 2 × Fin 2` (Alice's qubit first) as an operator of the two-qubit
configuration. -/
def toTQ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Sp qubitDim) (Sp qubitDim) ℂ :=
  Matrix.of fun x y => ρ ((x 0 : Fin 2), (x 1 : Fin 2)) ((y 0 : Fin 2), (y 1 : Fin 2))

/-- Binary entropy in bits. -/
noncomputable def binEnt2 (x : ℝ) : ℝ := -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- The eigenkets `|00⟩, |11⟩, |ψ−⟩` of the state (50). -/
noncomputable def ket50 (k : Fin 3) (x : Fin 2 × Fin 2) : ℂ :=
  match k with
  | 0 => if x = (0, 0) then 1 else 0
  | 1 => if x = (1, 1) then 1 else 0
  | 2 => bellAmp 3 x.1 x.2

/-- The state (50): `ρ = ¼|00⟩⟨00| + ¼|11⟩⟨11| + ½|ψ−⟩⟨ψ−|` on `Fin 2 × Fin 2`. -/
noncomputable def rho50 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x y =>
    ∑ k : Fin 3, (![1 / 4, 1 / 4, 1 / 2] k : ℂ) * ket50 k x * star (ket50 k y)

end LocalInfoDeficit


