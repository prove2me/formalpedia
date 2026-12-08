-- Prove2me | Definitions.hex_8b.hex_01.Def_FebitNonlocal_Encoding
-- name    : FebitNonlocal_Encoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:29.431988+00:00
-- url     : https://prove2.me/theorems/8b016b5f-be07-50ee-b5a8-32e198dd3ca7
-- title:
--   Section H: the 12-qubit encoding $\hat A_{jk}$, $\hat B_k$ (H.3), $\hat H_{jk}$, $\hat n_k$ (H.2), the encoded Section C protocol and the code space of (H.6)
-- statement:
--   Twelve qubits $(\theta,\text{side},\text{copy})$: two qubits $k,k'$ per fermionic mode $k=\theta_R,\theta_L$, $\theta\in\{\alpha,\beta,\gamma\}=\{0,1,2\}$. Pauli operators $X_q,Y_q,Z_q$.
--
--   - (H.3): $\hat B_k=Z_kZ_{k'}$; $\hat A_{\theta_R,\theta_L}=X_{\theta_R}X_{\theta_L}$; $\hat A_{\alpha_L,\beta_R}=X_{\alpha'_L}Z_{\alpha_L}X_{\beta'_R}Z_{\beta_R}$, $\hat A_{\beta_L,\gamma_R}$, $\hat A_{\gamma_L,\alpha_R}$ cyclically; $\hat A_{\alpha_L,\gamma_R}=Y_{\alpha'_L}Z_{\alpha_L}Y_{\gamma'_R}Z_{\gamma_R}$, $\hat A_{\beta_L,\alpha_R}$, $\hat A_{\gamma_L,\beta_R}$ cyclically.
--   - (H.2): $\hat H_{jk}=\tfrac12\hat A_{jk}(\hat B_j\hat B_k-1)$, $\hat n_k=(1-\hat B_k)/2$; $\hat H_{\theta_L\theta_R}=-\hat H_{\theta_R\theta_L}$ ($H_{jk}=i(f_j^\dagger f_k-f_k^\dagger f_j)$ is antisymmetric).
--   - Encoded protocol of Section C: each party $\theta$ applies $e^{-i(\pi/4)\hat H_{\theta_R\theta_L}}$ (C.2); after the redistribution $\sigma$, party $i$ applies $e^{-i\alpha_{i,x_i}\hat H_{iR\,iL}}$ (C.3) to the pair (received $(\sigma i)_L$, own $i_R$-mode) it holds, $\alpha_{A,0}=3\pi/8$, $\alpha_{A,1}=\pi/8$, $\alpha_{B/C,0}=\pi/2$, $\alpha_{B/C,1}=\pi/4$ (C.4)-(C.5), and measures the encoded occupations $(\hat n_{iR},\hat n_{iL})$, read as $(0,0)\mapsto0$, $(1,0)\mapsto1_+$, $(0,1)\mapsto1_-$, $(1,1)\mapsto2$; the outcome distribution is the Born rule.
--   - (H.6): the ten stabilizer conditions $Z_{\alpha_R}Z_{\alpha'_R}$, $Z_{\beta_R}Z_{\beta'_R}$, $Z_{\gamma_R}Z_{\gamma'_R}$, $-Z_{\alpha_L}Z_{\alpha'_L}$, $-Z_{\beta_L}Z_{\beta'_L}$, $-Z_{\gamma_L}Z_{\gamma'_L}$, $-Y_{\alpha_R}Y_{\alpha'_R}Y_{\alpha_L}X_{\alpha'_L}Y_{\beta_R}X_{\beta'_R}Y_{\beta_L}Y_{\beta'_L}$, its two cyclic images, and $Y_{\alpha_R}X_{\alpha'_R}Y_{\alpha_L}X_{\alpha'_L}Y_{\beta_R}X_{\beta'_R}Y_{\beta_L}X_{\beta'_L}Y_{\gamma_R}X_{\gamma'_R}Y_{\gamma_L}X_{\gamma'_L}$; the code space $\mathcal C_{\rm init}$ is their common $+1$ eigenspace.
--
--   **Formalization Note** The outcome labels $(1,0)\mapsto1_+$, $(0,1)\mapsto1_-$ correct the table printed in Step 5 of Section C (p. 25), which with $|01)_{iRiL}=f^\dagger_{iL}|\Omega)$ (C.1) assigns $01\mapsto1_+$; by (C.6) the state $U^\dagger|01)$ has $(u,v)=(\cos\alpha,-\sin\alpha)$, which for $B$, $x=0$ is $(u^-,v^-)$ of (B.18). See the theorem item.
-- source:
--   arXiv:2606.12363v1, Supplemental Materials C and H, pp. 24-25, 44-47, Eqs. (C.2)-(C.5), (H.1)-(H.6)

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game

open scoped ComplexConjugate Matrix

namespace FebitNonlocal

namespace Encoding

/-! ## The 12-qubit encoding of Supplemental Material H (pp. 44-47)

Each fermionic mode `θ_R`, `θ_L` (`θ ∈ {α, β, γ} = {0, 1, 2}`) is represented by two qubits
`θ_R, θ'_R` (resp. `θ_L, θ'_L`). A qubit is `(θ, side, copy)` with `side = 0` for `R`, `1` for `L`,
and `copy = 0` for the unprimed, `1` for the primed qubit. -/

/-- The twelve qubits. -/
abbrev Qubit := Fin 3 × Fin 2 × Fin 2

/-- Computational basis of the 12-qubit space (`true` = `|1⟩`). -/
abbrev QConf := Qubit → Bool

/-- `|b⟩ ↦ b` as an index of a `2 × 2` matrix. -/
def bitIdx (b : Bool) : Fin 2 := if b then 1 else 0

/-- The single-qubit operator `P` on qubit `q`, identity elsewhere. -/
def onQubit (q : Qubit) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix QConf QConf ℂ :=
  fun s t => if ∀ r, r ≠ q → s r = t r then P (bitIdx (s q)) (bitIdx (t q)) else 0

/-- Pauli `X`. -/
def pX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`. -/
def pZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `X_q`, `Y_q`, `Z_q` on qubit `(θ, side, copy)`. -/
def X (θ : Fin 3) (side copy : Fin 2) := onQubit (θ, side, copy) pX
/-- `Y` on a qubit. -/
def Y (θ : Fin 3) (side copy : Fin 2) := onQubit (θ, side, copy) pY
/-- `Z` on a qubit. -/
def Z (θ : Fin 3) (side copy : Fin 2) := onQubit (θ, side, copy) pZ

/-- Vertex operator (H.3): `B̂_k = Z_k Z_{k'}` for the mode `k = (θ, side)`. -/
def Bhat (θ : Fin 3) (side : Fin 2) : Matrix QConf QConf ℂ := Z θ side 0 * Z θ side 1

/-- Edge operator `Â_{θ_R, θ_L} = X_{θ_R} X_{θ_L}` (H.3). -/
def AhatOwn (θ : Fin 3) : Matrix QConf QConf ℂ := X θ 0 0 * X θ 1 0

/-- Edge operator `Â_{θ̃_L, θ_R}` for `θ̃ ≠ θ` (H.3):
`Â_{α_L,β_R} = X_{α'_L} Z_{α_L} X_{β'_R} Z_{β_R}` and cyclically (`θ = θ̃ + 1`);
`Â_{α_L,γ_R} = Y_{α'_L} Z_{α_L} Y_{γ'_R} Z_{γ_R}` and cyclically (`θ = θ̃ + 2`). -/
def AhatRecv (θt θ : Fin 3) : Matrix QConf QConf ℂ :=
  if θ = θt + 1 then X θt 1 1 * Z θt 1 0 * X θ 0 1 * Z θ 0 0
  else Y θt 1 1 * Z θt 1 0 * Y θ 0 1 * Z θ 0 0

/-- `Ĥ_{jk} = ½ Â_{jk} (B̂_j B̂_k − 1)` (H.2). -/
noncomputable def Hhat (A Bj Bk : Matrix QConf QConf ℂ) : Matrix QConf QConf ℂ :=
  ((1 / 2 : ℂ) • A) * (Bj * Bk - 1)

/-- `Ĥ_{θ_R, θ_L}`, the encoded hopping Hamiltonian on a party's own pair. -/
noncomputable def HhatOwn (θ : Fin 3) : Matrix QConf QConf ℂ :=
  Hhat (AhatOwn θ) (Bhat θ 0) (Bhat θ 1)

/-- `Ĥ_{iR, iL}` for the pair `(θ̃_L, θ_R)` held by party `θ` after receiving the half of `θ̃`
(Step 4): `Ĥ_{θ̃_L, θ_R}` for `θ̃ ≠ θ`, and `Ĥ_{θ_L, θ_R} = −Ĥ_{θ_R, θ_L}`
(`H_{jk} = i(f_j† f_k − f_k† f_j)` is antisymmetric) for a party that gets its own half back. -/
noncomputable def HhatRecv (θt θ : Fin 3) : Matrix QConf QConf ℂ :=
  if θt = θ then -HhatOwn θ else Hhat (AhatRecv θt θ) (Bhat θt 1) (Bhat θ 0)

/-- The gate `e^{−iαĤ}`. -/
noncomputable def gate (α : ℝ) (H : Matrix QConf QConf ℂ) : Matrix QConf QConf ℂ :=
  NormedSpace.exp ((-(Complex.I * α)) • H)

/-- The beam-splitter angles (C.4)-(C.5): `α_{A,0} = 3π/8`, `α_{A,1} = π/8`,
`α_{B/C,0} = π/2`, `α_{B/C,1} = π/4`. -/
noncomputable def angle (i : Fin 3) (x : Fin 2) : ℝ :=
  if i = 0 then (if x = 0 then 3 * Real.pi / 8 else Real.pi / 8)
  else (if x = 0 then Real.pi / 2 else Real.pi / 4)

/-- Encoded occupation `n̂_k = (1 − B̂_k)/2` (H.2). -/
noncomputable def nhat (θ : Fin 3) (side : Fin 2) : Matrix QConf QConf ℂ :=
  (1 / 2 : ℂ) • (1 - Bhat θ side)

/-- Projection on encoded occupation `b` of mode `(θ, side)`. -/
noncomputable def occProj (θ : Fin 3) (side : Fin 2) (b : Bool) : Matrix QConf QConf ℂ :=
  if b then nhat θ side else 1 - nhat θ side

/-- Occupations `(n_{iR}, n_{iL})` read as each outcome (Step 5 of Section C, labels corrected):
`(0,0) ↦ 0`, `(1,0) ↦ 1₊`, `(0,1) ↦ 1₋`, `(1,1) ↦ 2`. -/
def occOf : Outcome → Bool × Bool
  | .zero => (false, false)
  | .onePlus => (true, false)
  | .oneMinus => (false, true)
  | .two => (true, true)

/-- The encoded measurement of party `i` in wiring `σ`: the encoded occupations of the received
mode `i_R = (σ i)_L` and of the own mode `i_L = θ_R` (`θ = i`), labelled by `occOf`. -/
noncomputable def encMeas (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (a : Outcome) :
    Matrix QConf QConf ℂ :=
  occProj (σ i) 1 (occOf a).1 * occProj i 0 (occOf a).2

/-- The state after the protocol of Section C run with the encoded operators: each party `θ`
applies `e^{−i(π/4)Ĥ_{θ_R θ_L}}` (C.2) to the shared `ψ_init`, the halves are redistributed by
`σ`, and party `i` applies `e^{−iα_{i,xᵢ} Ĥ_{iR iL}}` (C.3) to the pair it holds. -/
noncomputable def finalState (ψinit : QConf → ℂ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 2) :
    QConf → ℂ :=
  (List.ofFn fun i : Fin 3 => gate (angle i (x i)) (HhatRecv (σ i) i)).prod *ᵥ
    ((List.ofFn fun θ : Fin 3 => gate (Real.pi / 4) (HhatOwn θ)).prod *ᵥ ψinit)

/-- Outcome distribution of the encoded protocol in wiring `σ`. -/
noncomputable def encProb (ψinit : QConf → ℂ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Outcome)
    (x : Fin 3 → Fin 2) : ℝ :=
  let s := finalState ψinit σ x
  (star s ⬝ᵥ ((List.ofFn fun i => encMeas σ i (a i)).prod *ᵥ s)).re

/-- The ten stabilizer conditions (H.6) defining `|ψ_init⟩` (indices `α, β, γ = 0, 1, 2`,
`R = 0`, `L = 1`, unprimed `0`, primed `1`). -/
noncomputable def stabilizers : Fin 10 → Matrix QConf QConf ℂ :=
  ![Z 0 0 0 * Z 0 0 1,
    Z 1 0 0 * Z 1 0 1,
    Z 2 0 0 * Z 2 0 1,
    -(Z 0 1 0 * Z 0 1 1),
    -(Z 1 1 0 * Z 1 1 1),
    -(Z 2 1 0 * Z 2 1 1),
    -(Y 0 0 0 * Y 0 0 1 * Y 0 1 0 * X 0 1 1 * Y 1 0 0 * X 1 0 1 * Y 1 1 0 * Y 1 1 1),
    -(Y 1 0 0 * Y 1 0 1 * Y 1 1 0 * X 1 1 1 * Y 2 0 0 * X 2 0 1 * Y 2 1 0 * Y 2 1 1),
    -(Y 2 0 0 * Y 2 0 1 * Y 2 1 0 * X 2 1 1 * Y 0 0 0 * X 0 0 1 * Y 0 1 0 * Y 0 1 1),
    Y 0 0 0 * X 0 0 1 * Y 0 1 0 * X 0 1 1 * Y 1 0 0 * X 1 0 1 * Y 1 1 0 * X 1 1 1 *
      Y 2 0 0 * X 2 0 1 * Y 2 1 0 * X 2 1 1]

/-- The code space `𝒞_init` of (H.6): common `+1` eigenspace of the ten conditions. -/
noncomputable def codeSpace : Submodule ℂ (QConf → ℂ) :=
  ⨅ k : Fin 10, LinearMap.ker (Matrix.toLin' (stabilizers k) - LinearMap.id)

end Encoding

end FebitNonlocal


