-- Prove2me | Definitions.hex_a8.hex_40.Def_XiaoAffineDiag_onQubit
-- name    : XiaoAffineDiag_onQubit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:34.272474+00:00
-- url     : https://prove2.me/theorems/a840c25b-02e8-50d1-9bdd-619023f88646
-- title:
--   Single-qubit and transversal gates, $K=SH$, $\mathrm{CH}_{a,d}$ and the Steane-code states $|\bar H\rangle$, $|\bar+\rangle$
-- statement:
--   $G_k$ denotes a single-qubit matrix $G$ acting on qubit $k$ of $n$ qubits, and $G^{\otimes n}$ denotes $G$ on every qubit (a transversal gate). The matrices are $H=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$, $S=\mathrm{diag}(1,i)$ and $K=SH=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\ i&-i\end{pmatrix}$ (Eq. (9)), and $\mathrm{CH}_{a,d}=|0\rangle\langle0|_a\otimes I+|1\rangle\langle1|_a\otimes H_d$.
--
--   The **Steane code** is built on the Hamming $[7,4]$ code $\{x\in\mathbb Z_2^7:h_r\cdot x=0,\ r=0,1,2\}$, where $h_r(j)$ is bit $r$ of $j+1$. $|\bar0\rangle$ (resp. $|\bar1\rangle$) is $8^{-1/2}$ times the sum of its even- (resp. odd-) weight codewords. So $X^{\otimes7}|\bar0\rangle=|\bar1\rangle$, and $H^{\otimes7}$ is the logical Hadamard. The logical states are $|\bar+\rangle=(|\bar0\rangle+|\bar1\rangle)/\sqrt2$, $|\bar H\rangle=\cos(\pi/8)|\bar0\rangle+\sin(\pi/8)|\bar1\rangle$ (the $+1$ eigenvector of $\bar H$) and $\bar T^\dagger|\bar+\rangle=(|\bar0\rangle+e^{-i\pi/4}|\bar1\rangle)/\sqrt2$.
--
--   **Formalization Note** The paper's example cultivates $|\bar H\rangle$ in the Steane code [11, 46, 47], and its printed states carry logical overbars. The code is therefore part of the setting.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Example 3, p. 5, Eq. (9) (PDF p. 5)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString

/-!
# Single-qubit gates on a register; the Steane code and the controlled-Hadamard example

arXiv:2610.03605v1, Example 3, p. 5, Eq. (9) (PDF p. 5).

* `G_k`: a single-qubit matrix `G` (indexed by `ZMod 2`) acting on qubit `k` of `n` qubits;
  `G^{⊗n}`: `G` on every qubit (a transversal gate).
* `H = (1/√2)[[1,1],[1,−1]]`, `S = diag(1, i)`, `T = diag(1, e^{iπ/4})`, `K = S H` (Eq. (9)).
* `CH_{a,d} = |0⟩⟨0|_a ⊗ I + |1⟩⟨1|_a ⊗ H_d`.
* The Steane code `[[7,1,3]]`: the Hamming code `{x ∈ ℤ₂⁷ : h_r · x = 0, r = 0, 1, 2}` with
  `h_r(j) =` bit `r` of `j + 1`; `|0̄⟩` (resp. `|1̄⟩`) is the normalized uniform superposition of
  its even- (resp. odd-) weight codewords, so that `X^{⊗7}|0̄⟩ = |1̄⟩` and `H^{⊗7}` is the logical
  Hadamard. Logical states: `|+̄⟩ = (|0̄⟩ + |1̄⟩)/√2`,
  `|H̄⟩ = cos(π/8)|0̄⟩ + sin(π/8)|1̄⟩` (the `+1` eigenvector of the logical `H̄`), and
  `T̄^†|+̄⟩ = (|0̄⟩ + e^{−iπ/4}|1̄⟩)/√2`.
-/

open Matrix

namespace XiaoAffineDiag

/-- A single-qubit matrix `G` on qubit `k` of `n` qubits (identity elsewhere). -/
def onQubit {n : ℕ} (k : Fin n) (G : Matrix (ZMod 2) (ZMod 2) ℂ) : Op n :=
  fun u v => ∏ j, if j = k then G (u j) (v j) else (if u j = v j then 1 else 0)

/-- The transversal gate `G^{⊗n}`: `G` on every qubit. -/
def transversal {n : ℕ} (G : Matrix (ZMod 2) (ZMod 2) ℂ) : Op n :=
  fun u v => ∏ j, G (u j) (v j)

/-- The Hadamard matrix. -/
noncomputable def hadamard1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => (Real.sqrt 2 : ℂ)⁻¹ * (if a = 1 ∧ b = 1 then -1 else 1)

/-- `S = diag(1, i)`. -/
noncomputable def sGate1 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a => if a = 0 then 1 else Complex.I

/-- `K = S H = (1/√2)[[1, 1], [i, −i]]` (Eq. (9)). -/
noncomputable def kGate1 : Matrix (ZMod 2) (ZMod 2) ℂ := sGate1 * hadamard1

/-- `|0⟩⟨0|` and `|1⟩⟨1|`. -/
def proj1 (b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a => if a = b then 1 else 0

/-- `CH_{a,d} = |0⟩⟨0|_a ⊗ I + |1⟩⟨1|_a ⊗ H_d`. -/
noncomputable def chGate {n : ℕ} (a d : Fin n) : Op n :=
  onQubit a (proj1 0) + onQubit a (proj1 1) * onQubit d hadamard1

/-- Rows of the parity-check matrix of the Hamming `[7,4]` code: `h_r(j)` is bit `r` of `j + 1`. -/
def hammingCheck (r : Fin 3) : Bits 7 :=
  fun j => (((j : ℕ) + 1) / 2 ^ (r : ℕ) : ℕ)

/-- `x` is a Hamming codeword. -/
def IsHammingWord (x : Bits 7) : Prop := ∀ r, hammingCheck r ⬝ᵥ x = 0

/-- The Steane logical basis state `|b̄⟩` (`b = 0, 1`): `8^{−1/2}` times the sum of the Hamming
codewords of weight parity `b`. -/
noncomputable def steaneBasis (b : ZMod 2) : Vec 7 :=
  fun x => by
    classical
    exact if IsHammingWord x ∧ (∑ j, x j) = b then ((Real.sqrt 8 : ℂ))⁻¹ else 0

/-- The logical `|H̄⟩ = cos(π/8)|0̄⟩ + sin(π/8)|1̄⟩` of the Steane code. -/
noncomputable def steaneH : Vec 7 :=
  (Real.cos (Real.pi / 8) : ℂ) • steaneBasis 0 + (Real.sin (Real.pi / 8) : ℂ) • steaneBasis 1

/-- The logical `|+̄⟩ = (|0̄⟩ + |1̄⟩)/√2` of the Steane code. -/
noncomputable def steanePlus : Vec 7 :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (steaneBasis 0 + steaneBasis 1)

/-- The logical `T̄^†|+̄⟩ = (|0̄⟩ + e^{−iπ/4}|1̄⟩)/√2` of the Steane code. -/
noncomputable def steaneTdagPlus : Vec 7 :=
  ((Real.sqrt 2 : ℂ))⁻¹ •
    (steaneBasis 0 + Complex.exp (-(Real.pi * Complex.I / 4)) • steaneBasis 1)

end XiaoAffineDiag


