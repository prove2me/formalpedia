-- Prove2me | Definitions.hex_31.hex_29.Def_AdiabaticQPE_Protocol
-- name    : AdiabaticQPE_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:50.857483+00:00
-- url     : https://prove2.me/theorems/31296578-5296-5ff1-a656-c2dba5c41f09
-- title:
--   Ancilla register, stage Hamiltonians $H^{(j)}(s)$, failure projector $\Pi_{\mathrm{fail}}$ and the choice of $A$
-- statement:
--   Let the system have state space $\mathbb C^d$ ($d=2^n$ for $n$ qubits) and let $\varepsilon>0$. Put $m=\lceil\log_2(1/\varepsilon)\rceil$ and $\nu=2^{-m-1}$ (Eq. (3)). The ancilla register has $m$ qubits $a_1,\dots,a_m$; a basis string $b\in\{0,1\}^m$ has bit $b_\ell=1$ when $a_\ell$ is in $|1\rangle$.
--
--   1. $\mathrm{val}(b)=\sum_{\ell=1}^m2^{-\ell}b_\ell$, the **center estimate** $\hat\lambda(b)=\mathrm{val}(b)+2^{-m-1}$ (Eq. (6)), and the **midpoint** of stage $j$, $\mu_j(b)=\sum_{\ell<j}2^{-\ell}b_\ell+2^{-j}$ (Eqs. (4)–(5)).
--   2. The **stage Hamiltonian** (Eq. (7)) on $\mathbb C^d\otimes(\mathbb C^2)^{\otimes m}$:
--   $$
--   H^{(j)}(s)=-(1-s)\,X_{a_j}+s\,(H_S\otimes I-I\otimes\mu_j)\,Z_{a_j}.
--   $$
--   3. The **valid-estimate projector** $G^\lambda=\sum_{b:\,|\hat\lambda(b)-\lambda|\le\varepsilon}|b\rangle\langle b|$ and the **failure projector** (Eq. (19))
--   $$
--   \Pi_{\mathrm{fail}}=I-\sum_\alpha\Pi_\alpha\otimes G^{\lambda_\alpha},
--   $$
--   $H_S=\sum_\alpha\lambda_\alpha\Pi_\alpha$ the spectral decomposition.
--   4. The initial state $|\psi\rangle_S|+\rangle^{\otimes m}_A$ and the full evolution $V_A=U_m\cdots U_1$, $U_j$ the stage-$j$ unitary at the stage duration, stage $1$ first.
--   5. The **adiabatic parameter** (Eq. (20)) $A=C_qL[\log(e+L)]^q$ with $L=1+\log(C_0m/\sqrt\delta)$.
--
--   **Formalization Note** Qubit $a_\ell$ is index $\ell-1$ of `Fin m`, so index $0$ is the most significant bit. $\Pi_\alpha$ is written as the sum of $|v_i\rangle\langle v_i|$ over the vectors of an orthonormal eigenbasis with eigenvalue $\lambda_\alpha$; grouping by eigenvalue gives (19) for any choice of eigenbasis.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Eqs. (3)–(7), p. 2; Eqs. (19)–(20), p. 4

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic
import Definitions.hex_b1.hex_0b.Def_BBPSSW_Distill_pauli

open Matrix
open scoped Kronecker

namespace AdiabaticQPE

open BBPSSW.Distill

/-!
# The adiabatic QPE protocol

Schmidhuber and Lloyd, *Adiabatic Quantum Phase Estimation*, arXiv:2605.22770v1,
Eqs. (3)–(7), pp. 2; Eq. (19) and Eq. (20), p. 4.

The system `S` has state space `ℂ^d` (`d = 2ⁿ` for `n` qubits); the ancilla register `A` has
`m` qubits `a₁, …, a_m`, here indexed by `ℓ : Fin m` (`a_{ℓ+1}` is index `ℓ`, so index `0` is
the most significant bit). An ancilla basis state is a bit string `b : Fin m → Fin 2`, the qubit
in `|1⟩` meaning bit `1` (`n_ℓ = (I − Z_{a_ℓ})/2` has eigenvalue `b_ℓ`). The joint space is
`ℂ^d ⊗ (ℂ²)^{⊗m}`, indexed by `Fin d × (Fin m → Fin 2)`, and `⊗ₖ` is the Kronecker product.
Stage `j` of the paper (`j = 1, …, m`) is index `j − 1 : Fin m`.
-/

/-- A one-qubit operator `σ` acting on ancilla qubit `ℓ` (identity on the other qubits). -/
def onQubit {m : ℕ} (ℓ : Fin m) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.of fun b b' => if ∀ k, k ≠ ℓ → b k = b' k then σ (b ℓ) (b' ℓ) else 0

/-- The bit `b_ℓ ∈ {0, 1}` as a real number. -/
def bitR {m : ℕ} (b : Fin m → Fin 2) (ℓ : Fin m) : ℝ :=
  ((b ℓ : ℕ) : ℝ)

/-- `val(b) = ∑_{ℓ=1}^m 2^{−ℓ} b_ℓ`, the eigenvalue of `B_m` on `|b⟩` (p. 2). -/
noncomputable def valBits {m : ℕ} (b : Fin m → Fin 2) : ℝ :=
  ∑ ℓ : Fin m, (1 / 2 : ℝ) ^ (ℓ.val + 1) * bitR b ℓ

/-- **Center estimate** `λ̂(b) = val(b) + 2^{−m−1}` (Eq. (6)). -/
noncomputable def centerEst {m : ℕ} (b : Fin m → Fin 2) : ℝ :=
  valBits b + (1 / 2 : ℝ) ^ (m + 1)

/-- **Midpoint** of stage `j` on the basis state `|b⟩`: `μ_j(b) = ∑_{ℓ<j} 2^{−ℓ} b_ℓ + 2^{−j}`
(Eqs. (4)–(5), paper indices `1, …, m`); here `j : Fin m` is paper stage `j + 1`. -/
noncomputable def midpoint {m : ℕ} (j : Fin m) (b : Fin m → Fin 2) : ℝ :=
  (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m => ℓ < j), (1 / 2 : ℝ) ^ (ℓ.val + 1) * bitR b ℓ)
    + (1 / 2 : ℝ) ^ (j.val + 1)

/-- **Stage Hamiltonian** (Eq. (7)):
`H^{(j)}(s) = −(1 − s) X_{a_j} + s (H_S ⊗ I − I ⊗ μ_j) Z_{a_j}` on `ℂ^d ⊗ (ℂ²)^{⊗m}`. -/
noncomputable def stageHam {d m : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (j : Fin m) (s : ℝ) :
    Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ :=
  (-((1 - s : ℝ) : ℂ)) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ onQubit j (pauli .x)) +
    ((s : ℝ) : ℂ) •
      ((H ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) -
          (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.diagonal (fun b => ((midpoint j b : ℝ) : ℂ))) *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ onQubit j (pauli .z)))

/-- **Valid-estimate projector** `G^λ = ∑_{b : |λ̂(b) − λ| ≤ ε} |b⟩⟨b|` (p. 4). -/
noncomputable def validEst (m : ℕ) (ε lam : ℝ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.diagonal fun b => if |centerEst b - lam| ≤ ε then 1 else 0

/-- **Failure projector** (Eq. (19)) `Π_fail = I − ∑_α Π_α ⊗ G^{λ_α}`. The spectral projector
`Π_α` of the eigenvalue `λ_α` is written as the sum of the rank-one projectors `|v_i⟩⟨v_i|` over
the vectors `v_i` of an orthonormal eigenbasis with eigenvalue `λ_α`; grouping the sum by
eigenvalue gives exactly (19), independently of the choice of eigenbasis. -/
noncomputable def failProj {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (m : ℕ)
    (ε : ℝ) : Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ :=
  1 - ∑ i : Fin d,
    Matrix.vecMulVec (⇑(hH.eigenvectorBasis i)) (star ⇑(hH.eigenvectorBasis i)) ⊗ₖ
      validEst m ε (hH.eigenvalues i)

/-- The ancilla initial state `|+⟩^{⊗m}` (all amplitudes `2^{−m/2}`). -/
noncomputable def plusState (m : ℕ) : (Fin m → Fin 2) → ℂ :=
  fun _ => (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ)

/-- The joint initial state `|ψ⟩_S |+⟩^{⊗m}_A`. -/
noncomputable def initState {d m : ℕ} (ψ : Fin d → ℂ) : Fin d × (Fin m → Fin 2) → ℂ :=
  fun p => ψ p.1 * plusState m p.2

/-- `m = ⌈log₂(1/ε)⌉` (Eq. (3)). -/
noncomputable def qpeBits (ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (1 / ε)⌉₊

/-- `ν = 2^{−m−1}` (Eq. (3)). -/
noncomputable def qpeNu (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (qpeBits ε + 1)

/-- **The choice of the adiabatic parameter** (Eq. (20)):
`A = C_q L [log(e + L)]^q` with `L = 1 + log(C₀ m / √δ)`. -/
noncomputable def qpeA (q C₀ Cq ε δ : ℝ) : ℝ :=
  let L := 1 + Real.log (C₀ * (qpeBits ε : ℝ) / Real.sqrt δ)
  Cq * L * Real.log (Real.exp 1 + L) ^ q

/-- **The full protocol** `V_A = U_m(T) ⋯ U_1(T)`: the product of the stage unitaries at the stage
duration `T`, stage `1` (index `0`) applied first. -/
noncomputable def qpeEvolution {d m : ℕ}
    (U : Fin m → ℝ → Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ) (T : ℝ) :
    Matrix (Fin d × (Fin m → Fin 2)) (Fin d × (Fin m → Fin 2)) ℂ :=
  ((List.ofFn fun j => U j T).reverse).prod

end AdiabaticQPE


