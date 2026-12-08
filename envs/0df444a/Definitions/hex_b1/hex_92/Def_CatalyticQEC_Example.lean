-- Prove2me | Definitions.hex_b1.hex_92.Def_CatalyticQEC_Example
-- name    : CatalyticQEC_Example
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:34.84+00:00
-- url     : https://prove2.me/theorems/b1928454-cfe9-5b1e-bb6c-b83a67c8841e
-- title:
--   Data of the [[3,1,3;2]] code of Sec. 7: H₄, H̃₄, the matrix (50), the basis (51), the states (52), U_Υ (53), the input of (54)
-- statement:
--   Three qubits $0,1,2$ (the paper's $1,2,3$); $|x_0x_1x_2\rangle$ is the basis vector of $x:\mathrm{Fin}\,3\to\mathbb Z_2$.
--
--   - `exH4` $=H_4=\begin{pmatrix}1&1&0\\1&0&1\end{pmatrix}$ ((49)); `exCode` $=\{a:\langle H_4,a\rangle=0\}$; `exHtilde` $=\tilde H_4=(\omega H_4;\bar\omega H_4)$ ((38)).
--   - `exH50`: the rows of the printed matrix (50); `exU`, `exV`: $u_1,u_2,u_3$, $v_1,v_2,v_3$ of (51).
--   - `ket3 a b c` $=|abc\rangle$; `exG` $=|\widetilde{000}\rangle=(|000\rangle+|110\rangle)/\sqrt2$.
--   - `ex52 x`: the right-hand sides of (52) for the label $x=x_0x_1x_2$ (printed $b_3b_2b_1$), with $|\widetilde{010}\rangle=(|000\rangle-|110\rangle)/\sqrt2$ entered in corrected form; `exVLabel x` $=b_1v_1+b_2v_2+b_3v_3$ with $b_1=x_2$, $b_2=x_1$, $b_3=x_0$.
--   - `tensor3 A B C` $=A\otimes B\otimes C$.
--   - `ex53`: the printed integer matrix of (53), rows and columns numbered by the binary value of $x_0x_1x_2$ (`binIdx`); `exU53` $=\tfrac1{\sqrt2}$`ex53` as an operator.
--   - `ex54in m` $=|m\rangle|\Phi_+\rangle^{\otimes2}$, Alice's qubits $1,2$ paired with Bob's $0,1$ ((54)).
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 7 (pp. 25-26)

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
# The data of the `[[3,1,3;2]]` EAQEC code (Sec. 7, pp. 25-26)

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 7.

Three qubits `0, 1, 2` (the paper's qubits 1, 2, 3); a ket `|x₀x₁x₂⟩` is the basis vector of
`x : Fin 3 → Z₂` and is written in this order. The printed matrices and states are transcribed from the
page images of pp. 25-26; the state `|0̃10⟩` of (52) is entered in its corrected form
`(|000⟩ - |110⟩)/√2` (the column of (53) for `|010⟩` and the definition `N_{v₂}|0̃00⟩`; see the
correction note of `example_3_1_3_2`).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace CatalyticQEC

/-- The quaternary parity check matrix `H₄ = (1 1 0; 1 0 1)` of (49). -/
def exH4 : Fin 2 → Fin 3 → F4 := ![![1, 1, 0], ![1, 0, 1]]

/-- The classical `[3, 1, 3]₄` code `{a : ⟨H₄, a⟩ = 0}`, `⟨h, a⟩ = Σ_j h_j† a_j`, `h† = h²` (p. 18). -/
def exCode : Submodule F4 (Fin 3 → F4) :=
  LinearMap.ker (Matrix.mulVecLin (fun i j => exH4 i j ^ 2))

/-- `H̃₄ = (ωH₄; ω̄H₄)` of (38), `ω̄ = ω²`. -/
def exHtilde : Fin 4 → Fin 3 → F4 :=
  ![omega • exH4 0, omega • exH4 1, omega ^ 2 • exH4 0, omega ^ 2 • exH4 1]

/-- The rows of the printed `4 × 6` matrix (50), each `(z|x)`. -/
def exH50 : Fin 4 → SympVec (Fin 3) :=
  ![(![1, 1, 0], ![0, 0, 0]), (![1, 0, 1], ![0, 0, 0]),
    (![0, 0, 0], ![1, 1, 0]), (![0, 0, 0], ![1, 0, 1])]

/-- `u₁, u₂, u₃` of (51). -/
def exU : Fin 3 → SympVec (Fin 3) :=
  ![(![1, 1, 0], ![0, 0, 0]), (![0, 0, 0], ![1, 1, 0]), (![1, 1, 1], ![0, 0, 0])]

/-- `v₁, v₂, v₃` of (51). -/
def exV : Fin 3 → SympVec (Fin 3) :=
  ![(![0, 0, 0], ![1, 0, 1]), (![1, 0, 1], ![0, 0, 0]), (![0, 0, 0], ![1, 1, 1])]

/-- The basis ket `|abc⟩` of three qubits. -/
def ket3 (a b c : ZMod 2) : Bits (Fin 3) → ℂ := fun y => if y = ![a, b, c] then 1 else 0

/-- `|0̃00⟩ = (|000⟩ + |110⟩)/√2` (p. 25). -/
def exG : Bits (Fin 3) → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ket3 0 0 0 + ket3 1 1 0)

/-- The right-hand sides of (52): `|b̃⟩` for the label `b = x₀x₁x₂` (printed `b₃b₂b₁`), with
`|0̃10⟩ = (|000⟩ - |110⟩)/√2` (corrected). -/
def ex52 (x : Bits (Fin 3)) : Bits (Fin 3) → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (if x = ![0, 0, 0] then ket3 0 0 0 + ket3 1 1 0
    else if x = ![0, 0, 1] then ket3 1 0 1 + ket3 0 1 1
    else if x = ![0, 1, 0] then ket3 0 0 0 - ket3 1 1 0
    else if x = ![0, 1, 1] then -ket3 1 0 1 + ket3 0 1 1
    else if x = ![1, 0, 0] then ket3 1 1 1 + ket3 0 0 1
    else if x = ![1, 0, 1] then ket3 0 1 0 + ket3 1 0 0
    else if x = ![1, 1, 0] then -ket3 1 1 1 + ket3 0 0 1
    else ket3 0 1 0 - ket3 1 0 0)

/-- The vector `b₁v₁ + b₂v₂ + b₃v₃` for the label `x = b₃b₂b₁` (so `x₂ = b₁`, `x₁ = b₂`, `x₀ = b₃`). -/
def exVLabel (x : Bits (Fin 3)) : SympVec (Fin 3) :=
  x 2 • exV 0 + x 1 • exV 1 + x 0 • exV 2

/-- The tensor product `A ⊗ B ⊗ C` of three single-qubit operators. -/
def tensor3 (A B C : Matrix (ZMod 2) (ZMod 2) ℂ) : Op (Fin 3) :=
  fun a b => A (a 0) (b 0) * B (a 1) (b 1) * C (a 2) (b 2)

/-- The printed `8 × 8` integer matrix of (53) (without the factor `1/√2`); rows and columns are
numbered `0, …, 7` by the binary value of `x₀x₁x₂`. -/
def ex53 : Matrix (Fin 8) (Fin 8) ℂ :=
  !![1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 1;
     0, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 1, 0, -1, 0, 0, 0, 0;
     1, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, -1, 0]

/-- The binary value `4x₀ + 2x₁ + x₂` of a three-qubit label. -/
def binIdx (x : Bits (Fin 3)) : Fin 8 :=
  Fin.ofNat 8 (4 * (x 0).val + 2 * (x 1).val + (x 2).val)

/-- The encoding unitary `U_Υ` of (53), `(1/√2) × ex53`, as an operator on three qubits. -/
def exU53 : Op (Fin 3) := fun y x => (Real.sqrt 2 : ℂ)⁻¹ * ex53 (binIdx y) (binIdx x)

/-- The input `|m⟩|Φ₊⟩^{⊗2}` of (54): Alice's qubit `0` holds the message bit `m`, her qubits `1, 2`
are paired with Bob's qubits `0, 1`. -/
def ex54in (m : ZMod 2) : Bits (Fin 3) × Bits (Fin 2) → ℂ :=
  fun p => if p.1 = ![m, p.2 0, p.2 1] then (1 / 2 : ℂ) else 0

end CatalyticQEC


