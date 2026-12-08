-- Prove2me | Definitions.hex_08.hex_9c.Def_BNSNoisyChannel_Examples
-- name    : BNSNoisyChannel_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:43:59.899501+00:00
-- url     : https://prove2.me/theorems/089cab13-b661-5f21-b589-2b8bfaab95d5
-- title:
--   Example states and operations of Sec. VII A, Example 1, Example 2 and Sec. XI (Pauli outcome operations)
-- statement:
--   The paper's basis vectors $|1\rangle,|2\rangle,\dots$ are the indices $0,1,\dots$.
--
--   * **Sec. VII A.** On $\mathbb C^3$: $P_{12}$ projects onto $\operatorname{span}\{|1\rangle,|2\rangle\}$, $P_3$ onto $|3\rangle$, $\rho_p=\frac p2P_{12}+(1-p)P_3$, and $\mathcal E(X)=P_{12}XP_{12}$.
--   * **Example 1.** On $\mathbb C^4$: $P_{12}$, $P_{34}$, $U=|3\rangle\langle1|+|4\rangle\langle2|+|1\rangle\langle3|+|2\rangle\langle4|$ (7.46), the channel $\mathcal N(X)=P_{12}XP_{12}+U^\dagger P_{34}XP_{34}U$ (7.47) and the encoding $\mathcal C(X)=\frac12P_{12}XP_{12}+\frac12UP_{12}XP_{12}U^\dagger+P_{34}XP_{34}$ (7.48).
--   * **Example 2.** System 1 is qubits $A,B$ and system 2 is qubits $C,D$, ordered $(A,B)\otimes(C,D)$. The four Bell states $(|00\rangle\pm|11\rangle)/\sqrt2$, $(|01\rangle\pm|10\rangle)/\sqrt2$; the state $\rho_{12}=\frac{I_A}2\otimes|\psi_{BD}\rangle\langle\psi_{BD}|\otimes\frac{I_C}2$ (7.55); the operation $\mathcal E(\rho_{AB})=\rho_A\otimes|0\rangle\langle0|$ that keeps the first qubit and resets the second (7.56)–(7.57).
--   * **Sec. XI.** Pauli matrices $\sigma_0=I,\sigma_x,\sigma_y,\sigma_z$; the outcome operations $\mathcal N_m(X)=\sigma_mX\sigma_m/4$ (11.8)–(11.11); $U=I\otimes|1\rangle\langle1|+\sigma_x\otimes|2\rangle\langle2|+\sigma_y\otimes|3\rangle\langle3|+\sigma_z\otimes|4\rangle\langle4|$ on qubit $\otimes\mathbb C^4$ (11.3) and the channel $X\mapsto\operatorname{tr}_E\big(U(X\otimes I/4)U^\dagger\big)$ (11.4).
--
--   **Formalization Note** Each object is written exactly as printed (one-line matrix or map definitions); the Bell state is indexed by $k\in\{0,1,2,3\}$ so that statements can quantify over all four.
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Sec. VII A, p. 10; Sec. VII D, Eqs. (7.46)–(7.48), p. 12; Sec. VII E, Eqs. (7.55)–(7.57), p. 13; Sec. XI, Eqs. (11.2)–(11.11), p. 20

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix
open scoped ComplexOrder

namespace BNSNoisyChannel

/-!
# The explicit states and operations of the paper's examples

Barnum, Nielsen, Schumacher, arXiv:quant-ph/9702049v1: Sec. VII A (p. 10), Example 1
(Sec. VII D, Eqs. (7.46)–(7.48), p. 12), Example 2 (Sec. VII E, Eqs. (7.55)–(7.57), p. 13),
Sec. XI (Eqs. (11.2)–(11.11), p. 20).

Basis vectors `|1⟩, |2⟩, …` of the paper are indices `0, 1, …` of `Fin d`.

* Sec. VII A: on `ℂ³`, `ρ_p = (p/2) P₁₂ + (1 − p) P₃` and `E(X) = P₁₂ X P₁₂`.
* Example 1: on `ℂ⁴`, `U = |3⟩⟨1| + |4⟩⟨2| + |1⟩⟨3| + |2⟩⟨4|`,
  `N(X) = P₁₂ X P₁₂ + U† P₃₄ X P₃₄ U` (7.47), `C(X) = ½ P₁₂ X P₁₂ + ½ U P₁₂ X P₁₂ U† + P₃₄ X P₃₄` (7.48).
* Example 2: qubits `A, B` (system 1) and `C, D` (system 2), `ρ₁₂ = I_A/2 ⊗ |ψ_{BD}⟩⟨ψ_{BD}| ⊗ I_C/2`
  with `|ψ_{BD}⟩` a Bell state (7.55), and `E(ρ_{AB}) = ρ_A ⊗ |0⟩⟨0|` (7.56). System 1 is
  `ℂ^(Fin 2 × Fin 2)` (first factor `A`, second `B`), system 2 is `ℂ^(Fin 2 × Fin 2)` (first `C`,
  second `D`).
* Sec. XI: Pauli matrices `σ₀ = I, σ₁ = σ_x, σ₂ = σ_y, σ₃ = σ_z`; outcome operations
  `N_m(X) = σ_m X σ_m / 4` (11.8)–(11.11); `U = Σ_m σ_m ⊗ |m⟩⟨m|` on qubit ⊗ `ℂ⁴` (11.3), and the
  unobserved channel `X ↦ tr_E(U (X ⊗ I/4) U†)` (11.4).
-/

/-! ## Sec. VII A -/

/-- The projector `P₁₂` onto `span{|1⟩, |2⟩}` in `ℂ³`. -/
def P12_3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => if (i : ℕ) < 2 then 1 else 0

/-- The projector `P₃` onto `span{|3⟩}` in `ℂ³`. -/
def P3_3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => if (i : ℕ) = 2 then 1 else 0

/-- Sec. VII A: the state `ρ_p = (p/2) P₁₂ + (1 − p) P₃`. -/
noncomputable def rhoP (p : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((p / 2 : ℝ) : ℂ) • P12_3 + ((1 - p : ℝ) : ℂ) • P3_3

/-- Sec. VII A: the (non-trace-preserving) operation `E(X) = P₁₂ X P₁₂`. -/
def projOp12 : Op (Fin 3) (Fin 3) := fun X => P12_3 * X * P12_3

/-! ## Example 1 (Sec. VII D) -/

/-- The projector `P₁₂` onto `span{|1⟩, |2⟩}` in `ℂ⁴`. -/
def P12 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => if (i : ℕ) < 2 then 1 else 0

/-- The projector `P₃₄` onto `span{|3⟩, |4⟩}` in `ℂ⁴`. -/
def P34 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => if 2 ≤ (i : ℕ) then 1 else 0

/-- Eq. (7.46): `U = |3⟩⟨1| + |4⟩⟨2| + |1⟩⟨3| + |2⟩⟨4|`. -/
def U4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.single 2 0 1 + Matrix.single 3 1 1 + Matrix.single 0 2 1 + Matrix.single 1 3 1

/-- Eq. (7.47): the channel `N(X) = P₁₂ X P₁₂ + U† P₃₄ X P₃₄ U`. -/
def ex1Channel : Op (Fin 4) (Fin 4) :=
  fun X => P12 * X * P12 + U4ᴴ * P34 * X * P34 * U4

/-- Eq. (7.48): the encoding `C(X) = ½ P₁₂ X P₁₂ + ½ U P₁₂ X P₁₂ U† + P₃₄ X P₃₄`. -/
noncomputable def ex1Encoding : Op (Fin 4) (Fin 4) :=
  fun X => (1 / 2 : ℂ) • (P12 * X * P12) + (1 / 2 : ℂ) • (U4 * P12 * X * P12 * U4ᴴ) + P34 * X * P34

/-! ## Example 2 (Sec. VII E) -/

/-- The four Bell states on two qubits: `(|00⟩ ± |11⟩)/√2` (`k = 0, 1`) and
`(|01⟩ ± |10⟩)/√2` (`k = 2, 3`). -/
noncomputable def bell (k : Fin 4) : Fin 2 × Fin 2 → ℂ := fun p =>
  let sgn : ℂ := if (k : ℕ) % 2 = 0 then 1 else -1
  if (k : ℕ) < 2 then
    (if p = (0, 0) then 1 else if p = (1, 1) then sgn else 0) / (Real.sqrt 2 : ℂ)
  else
    (if p = (0, 1) then 1 else if p = (1, 0) then sgn else 0) / (Real.sqrt 2 : ℂ)

/-- Eq. (7.55): `ρ₁₂ = I_A/2 ⊗ |ψ_{BD}⟩⟨ψ_{BD}| ⊗ I_C/2` on `(A, B) ⊗ (C, D)`, with `|ψ_{BD}⟩` the
Bell state `bell k` (first factor `B`, second `D`). -/
noncomputable def ex2State (k : Fin 4) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  fun x y =>
    (if x.1.1 = y.1.1 then (1 / 2 : ℂ) else 0) * (if x.2.1 = y.2.1 then (1 / 2 : ℂ) else 0) *
      (bell k (x.1.2, x.2.2) * star (bell k (y.1.2, y.2.2)))

/-- Eq. (7.56): `E(ρ_{AB}) = ρ_A ⊗ |0⟩⟨0|` — keep the first qubit, reset the second to `|0⟩`. -/
def ex2Channel : Op (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  fun X x y => (∑ k, X (x.1, k) (y.1, k)) * (if x.2 = 0 ∧ y.2 = 0 then 1 else 0)

/-! ## Sec. XI: the teleportation channel -/

/-- Pauli matrices `σ₀ = I, σ₁ = σ_x, σ₂ = σ_y, σ₃ = σ_z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Eqs. (11.8)–(11.11): the outcome operations `N_m(X) = σ_m X σ_m / 4`. -/
noncomputable def teleOutcome (m : Fin 4) : Op (Fin 2) (Fin 2) :=
  fun X => (1 / 4 : ℂ) • (pauli m * X * pauli m)

/-- Eq. (11.3): `U = I ⊗ |1⟩⟨1| + σ_x ⊗ |2⟩⟨2| + σ_y ⊗ |3⟩⟨3| + σ_z ⊗ |4⟩⟨4|` on
qubit ⊗ environment `ℂ⁴`. -/
def teleUnitary : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  ∑ m : Fin 4, kroneckerMap (· * ·) (pauli m) (Matrix.single m m 1)

/-- Eq. (11.4): `N(X) = tr_E(U (X ⊗ I/4) U†)`. -/
noncomputable def teleDilation : Op (Fin 2) (Fin 2) :=
  fun X i j => ∑ e : Fin 4,
    (teleUnitary * kroneckerMap (· * ·) X ((1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      teleUnitaryᴴ) (i, e) (j, e)

end BNSNoisyChannel


