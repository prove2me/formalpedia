-- Prove2me | Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
-- name    : XiaoAffineDiag_noisyMat
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:51.067115+00:00
-- url     : https://prove2.me/theorems/7e91c3a4-bbc0-534e-8380-a6c4dfd08315
-- title:
--   Circuit-level Pauli faults, noisy output, back-propagation, syndrome law and Algorithm 1
-- statement:
--   For a circuit with layers $U_1,\dots,U_T$, a **fault configuration** $e=(e_{1/2},\dots,e_{T+1/2})$ places a Pauli string $e_{j-1/2}$ right before layer $j$, and $e_{T+1/2}$ after the last layer (Section S3.1). The noisy circuit is $U_e=e_{T+1/2}U_Te_{T-1/2}\cdots U_1e_{1/2}$, the noisy output is $\rho_e=U_e\rho_{\rm ini}U_e^\dagger$ with $\rho_{\rm ini}=|\Omega\rangle\langle\Omega|$, and circuit-level stochastic Pauli noise is a probability law $p$ on fault configurations. With $U_{1,j}$ the product of the layers before fault position $j$, the **back-propagated fault** is $e^{\rm ini}_{j-1/2}=U_{1,j}^\dagger e_{j-1/2}U_{1,j}$, and $e^{\rm ini}$ is the product of all of them, latest first, so that $U_e=U\,e^{\rm ini}$. A measurement propagates to $M^{\rm ini}=U^\dagger MU$.
--
--   Expectations are $\langle A\rangle_e=\operatorname{Tr}(A\rho_e)$, and the physical syndrome law is the Born rule $\Pr(\mathbf s|e)=\operatorname{Tr}(\Pi_{\mathbf s}\rho_e)$. Theorem 3 uses $V=\{\mathbf r:\langle M^{(\mathbf r)}\rangle_e=\pm1\}$ and $V^\perp=\{\mathbf s:\mathbf r\cdot\mathbf s=0\ \forall\mathbf r\in V\}$.
--
--   **Algorithm 1** (p. 3): $K_i=[(e^{\rm ini})^\dagger,M_i^{\rm ini}]$ with the group commutator $[a,b]=aba^{-1}b^{-1}$, $B_{ij}=\langle K_i,S_j\rangle$ for the initial stabilizer generators $S_j$, and in steps 5–6 the output $\mathbf s=\mathbf s_0+N\mathbf z$ with $\mathbf z$ uniform. Its output law is the image of the uniform law under $\mathbf z\mapsto\mathbf s_0+N\mathbf z$.
--
--   **Formalization Note** Fault position $j-1/2$ is Lean index $j-1\in\{0,\dots,T\}$, and Lean layer $j-1$ is the paper's layer $j$.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, p. 3, Eq. (4), Theorem 3, Eq. (5), Algorithm 1; Section S3.1, Eqs. (S21)-(S32), SM pp. 6-7 (PDF pp. 13-14); Section S1.1, SM p. 2

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

/-!
# Circuit-level Pauli faults, the noisy output, back-propagation, syndrome law and Algorithm 1

arXiv:2610.03605v1, p. 3, Eq. (4), Theorem 3, Eq. (5), Algorithm 1; Section S3.1,
Eqs. (S21)–(S32), SM pp. 6–7 (PDF pp. 13–14); Section S1.1 (noise model), SM p. 2.

For a circuit `C` with `T = C.length` layers `U_1, …, U_T` (Lean index `0, …, T − 1`):

* A **fault configuration** `e : Fin (T + 1) → PauliString n`; `e j` is the paper's `e_{j+1/2}`,
  the Pauli fault right before layer `j + 1` (Lean layer `j`), and `e T` acts after the last layer.
* The noisy circuit `U_e = e_T U_T e_{T−1} ⋯ U_1 e_0` and the noisy output `U_e|Ω⟩`
  (`ρ_e = U_e ρ_ini U_e†`).
* `U_{1,j}` = product of the layers before fault `j`; the back-propagated fault
  `e^ini_j = U_{1,j}† e_j U_{1,j}`; `e^ini = e^ini_T ⋯ e^ini_0`, so that `U_e = U e^ini`; the
  back-propagated measurement `M^ini = U† M U`.
* `⟨A⟩_e = Tr(A ρ_e)`; the physical syndrome law `Pr(s|e) = Tr(Π_s ρ_e)` (Born rule).
* `V = {r : ⟨M^(r)⟩_e = ±1}`; `V⊥ = {s : r·s = 0 ∀ r ∈ V}`.
* Algorithm 1: `K_i = [(e^ini)†, M_i^ini]` (group commutator `[a,b] = a b a⁻¹ b⁻¹`),
  `B_ij = ⟨K_i, S_j⟩`; and the output law of steps 5–6, `s = s₀ + N z` with `z` uniform.
-/

open Matrix

namespace XiaoAffineDiag

/-- A circuit-level Pauli fault configuration of a circuit with `T` layers. -/
abbrev FaultConfig (n T : ℕ) := Fin (T + 1) → PauliString n

/-- The layer of `C` with Lean index `j` (the identity layer if out of range). -/
def layerAt {n : ℕ} (C : Circuit n) (j : ℕ) : Layer n := C.getD j []

/-- `U_{1,j}`: product of the layers before fault position `j` (layers `0, …, j − 1`). -/
noncomputable def prefixMat {n : ℕ} (C : Circuit n) (j : ℕ) : Op n :=
  seqProd ((C.take j).map layerMat)

/-- The noisy circuit `U_e = e_T U_T e_{T−1} ⋯ U_1 e_0`. -/
noncomputable def noisyMat {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) : Op n :=
  seqProd (List.ofFn fun j : Fin (C.length + 1) =>
    pauliMat (e j) * (if (j : ℕ) = 0 then (1 : Op n) else layerMat (layerAt C ((j : ℕ) - 1))))

/-- The back-propagated fault `e^ini_j = U_{1,j}† e_j U_{1,j}`. -/
noncomputable def backprop {n : ℕ} (C : Circuit n) (j : ℕ) (P : Op n) : Op n :=
  (prefixMat C j)ᴴ * P * prefixMat C j

/-- `e^ini = e^ini_T ⋯ e^ini_0`, the product of all faults propagated to the input. -/
noncomputable def eIni {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) : Op n :=
  seqProd (List.ofFn fun j : Fin (C.length + 1) => backprop C j (pauliMat (e j)))

/-- `M^ini = U† M U`. -/
noncomputable def mIni {n : ℕ} (C : Circuit n) (M : Op n) : Op n :=
  (circuitMat C)ᴴ * M * circuitMat C

/-- The noisy output vector `U_e|Ω⟩`. -/
noncomputable def noisyOut {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (Ω : Vec n) :
    Vec n :=
  noisyMat C e *ᵥ Ω

/-- The ideal output `|ϕ⟩ = U|Ω⟩`. -/
noncomputable def idealOut {n : ℕ} (C : Circuit n) (Ω : Vec n) : Vec n :=
  circuitMat C *ᵥ Ω

/-- `⟨A⟩_e = Tr(A ρ_e)` with `ρ_e = U_e|Ω⟩⟨Ω|U_e†`. -/
noncomputable def noisyExpect {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (Ω : Vec n)
    (A : Op n) : ℂ :=
  expect A (noisyOut C e Ω)

/-- The physical syndrome law `Pr(s|e) = Tr(Π_s ρ_e)` (Born rule). -/
noncomputable def syndProb {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (Ω : Vec n)
    (M : Fin m → PauliString n) (s : Fin m → ZMod 2) : ℝ :=
  (noisyExpect C e Ω (syndProj M s)).re

/-- `V = {r ∈ ℤ₂^m : ⟨M^(r)⟩_e = ±1}`, the labels with deterministic outcome. -/
def detSet {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (Ω : Vec n)
    (M : Fin m → PauliString n) : Set (Fin m → ZMod 2) :=
  {r | noisyExpect C e Ω (checkProd M r) = 1 ∨ noisyExpect C e Ω (checkProd M r) = -1}

/-- The orthogonal complement `W⊥ = {s : r · s = 0 for all r ∈ W}` in `ℤ₂^m`. -/
def perpSet {m : ℕ} (W : Set (Fin m → ZMod 2)) : Set (Fin m → ZMod 2) :=
  {s | ∀ r ∈ W, r ⬝ᵥ s = 0}

/-- `K_i = [(e^ini)†, M_i^ini] = (e^ini)† M_i^ini e^ini (M_i^ini)†` (Algorithm 1, step 2). -/
noncomputable def commK {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length)
    (M : Fin m → PauliString n) (i : Fin m) : Op n :=
  (eIni C e)ᴴ * mIni C (pauliMat (M i)) * eIni C e * (mIni C (pauliMat (M i)))ᴴ

/-- `B_ij = ⟨K_i, S_j⟩ ∈ 𝔽₂` (Algorithm 1, step 2). -/
noncomputable def algB {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length)
    (M : Fin m → PauliString n) (S : Fin n → PauliString n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => binComm (commK C e M i) (pauliMat (S j))

/-- Output law of Algorithm 1, steps 5–6: `s = s₀ + N z` with `z ∈ ℤ₂^d` uniform. -/
noncomputable def alg1Law {m d : ℕ} (s₀ : Fin m → ZMod 2) (N : Matrix (Fin m) (Fin d) (ZMod 2)) :
    PMF (Fin m → ZMod 2) :=
  (PMF.uniformOfFintype (Fin d → ZMod 2)).map fun z => s₀ + N *ᵥ z

end XiaoAffineDiag


