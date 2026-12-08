-- Prove2me | Definitions.hex_7d.hex_51.Def_ExplicitSuperadd_FinalParams
-- name    : ExplicitSuperadd_FinalParams
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:10.248235+00:00
-- url     : https://prove2.me/theorems/7d51990d-575f-517e-a99e-6f6c2ff819eb
-- title:
--   Parameters of Table II ($M=2^{27}$, $\gamma=1-10^{-6}$, $C_1=2\times10^8$, $\theta$, $P_r$, $C_{2,r}$, $L_r$, $q_r$, $Q_r$), $F$, $\Phi_r$ and $\widehat\Lambda_r$
-- statement:
--   For each integer $r\ge1$ (Table II, Supplement p. 12): $M=2^{27}$, $\gamma=1-10^{-6}$, $C_1=2\times10^8$, $k=M^r$, $A_r=(M+9)^r-M^r$, $\theta=10001/10000$, $P_r=\big(2\lceil\sqrt{C_1}k\rceil\big)^{k(k-1)}$, $C_{2,r}=10001\sqrt2\sqrt{(M+9)^r-M^r}$, $L_r=\big\lceil\log(2P_r/10^{-6})/(2\log\theta)\big\rceil$, $q_r=2+\big\lceil L_r[4\log_2(4M-1)+2\log_2k]\big\rceil$ (Eq. (66)), $Q_r=2^{q_r}$. $F$ is the operator (14) for the tensor adder family $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$ ($I\in[M]^r$, $Q=Q_r$) with $C_1$, $C_2=C_{2,r}$, $L=L_r$, and $\Phi_r=\Phi^{(k)}_{n,H}$ with $k=M^r$, $n=Q_r^{2r}$, $H=\sqrt\gamma(I+F)^{-1/2}$ (Supplement p. 13). With $m=27r$, $W_{uv}=\bigotimes_{j=1}^mX^{u_j}Z^{v_j}$ ($u,v\in\{0,1\}^m$) and a post-processing channel $\mathcal R_r$, the final channel is $\widehat\Lambda_r(\rho)=\sum_{u,v}W_{uv}\Lambda_r(\langle u,v|\rho|u,v\rangle)W_{uv}^\dagger$ with $\Lambda_r=\mathcal R_r\circ\Phi_r$ (Eq. (69)), on inputs of dimension $k^2Q_r^{2r}$.
--
--   **Formalization Note** The ceilings of $L_r$ and $q_r$ have positive arguments and are natural-number ceilings; $P_r$ uses the integer ceiling. The paper asserts the existence of the post-processing channel $\mathcal R_r$ without constructing it, so $\widehat\Lambda_r$ (`LambdaHat`) takes $\mathcal R_r$ as a parameter, whose output $M_k$, $k=2^{27r}$, is written on $27r$ qubits.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplement Table II and Eq. (66), pp. 12-13 (PDF 17-18)

import Mathlib
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

/-!
# The explicit parameters of Table II and the channels `Φ_r`

H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplement pp. 12-13 (Table II, Eq. (66)).
-/

noncomputable section

namespace ExplicitSuperadd

open Matrix

/-- `M = 2^27` (Table II). -/
def Mfin : ℕ := 2 ^ 27

/-- `γ = 1 − 10^{-6}` (Table II). -/
def gammaFin : ℝ := 1 - 1 / 10 ^ 6

/-- `C₁ = 2 × 10^8` (Table II). -/
def C1fin : ℝ := 2 * 10 ^ 8

/-- `θ = 10001/10000`. -/
def thetaFin : ℝ := 10001 / 10000

/-- `k = M^r`. -/
def kr (r : ℕ) : ℕ := Mfin ^ r

/-- `A_r = (M + 9)^r − M^r`. -/
def Ar (r : ℕ) : ℕ := (Mfin + 9) ^ r - Mfin ^ r

/-- `P_r = (2⌈√C₁ k⌉)^{k(k−1)}`. -/
def Pr (r : ℕ) : ℝ :=
  (2 * (⌈Real.sqrt C1fin * (kr r : ℝ)⌉ : ℝ)) ^ (kr r * (kr r - 1))

/-- `C_{2,r} = 10001 √2 √((M + 9)^r − M^r)` (Table II). -/
def C2r (r : ℕ) : ℝ := 10001 * Real.sqrt 2 * Real.sqrt (Ar r)

/-- `L_r = ⌈log(2P_r/10^{-6}) / (2 log θ)⌉` (Table II). -/
def Lr (r : ℕ) : ℕ := ⌈Real.log (2 * Pr r / (1 / 10 ^ 6)) / (2 * Real.log thetaFin)⌉₊

/-- `q_r = 2 + ⌈L_r [4 log₂(4M − 1) + 2 log₂ k]⌉` (Eq. (66)). -/
def qr (r : ℕ) : ℕ :=
  2 + ⌈(Lr r : ℝ) * (4 * Real.logb 2 (4 * (Mfin : ℝ) - 1) + 2 * Real.logb 2 (kr r))⌉₊

/-- `Q_r = 2^{q_r}`. -/
def Qr (r : ℕ) : ℕ := 2 ^ qr r

instance (r : ℕ) : NeZero (Qr r) := ⟨by unfold Qr; positivity⟩

/-- `F` of Eq. (14) for the tensor adder family with `M = 2^27`, `Q = Q_r`, `C₁ = 2 × 10^8`,
`C₂ = C_{2,r}`, `L = L_r`; an operator on `ℂ^n`, `n = Q_r^{2r}`. -/
def Fr (r : ℕ) : Matrix (Fin r → ZMod (Qr r) × ZMod (Qr r)) (Fin r → ZMod (Qr r) × ZMod (Qr r)) ℂ :=
  Fop (Uadd (Qr r) Mfin r) C1fin (C2r r) (Lr r)

/-- `Φ_r = Φ^{(k)}_{n,H}` with `k = M^r`, `n = Q_r^{2r}`, `H = √γ (I + F)^{-1/2}`, `γ = 1 − 10^{-6}`
(Supplement p. 13). -/
def PhiR (r : ℕ) :
    Matrix (Fin r → ZMod (Qr r) × ZMod (Qr r)) (Fin r → ZMod (Qr r) × ZMod (Qr r)) ℂ →
      Matrix (Fin r → Fin Mfin) (Fin r → Fin Mfin) ℂ :=
  chanPhi (Uadd (Qr r) Mfin r) (Hop gammaFin (Fr r))

/-- The `m`-qubit Pauli operator `W_{uv} = ⨂_{j=1}^m X^{u_j} Z^{v_j}` for `u, v ∈ {0,1}^m`
(Supplement p. 13), with `X|b⟩ = |b + 1⟩`, `Z|b⟩ = (−1)^b |b⟩`:
`(W_{uv})_{x,y} = ∏_j [x_j = y_j + u_j] (−1)^{v_j y_j}`. -/
def pauliQubits {m : ℕ} (u v : Fin m → Fin 2) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun x y => ∏ j, if x j = y j + u j then (-1 : ℂ) ^ ((v j : ℕ) * (y j : ℕ)) else 0

/-- The final channel `Λ̂_r` of Eq. (69) (Supplement p. 13):
`Λ̂_r(ρ) = ∑_{u,v ∈ {0,1}^m} W_{uv} Λ_r(⟨u,v|ρ|u,v⟩) W_{uv}†` with `m = 27 r` and
`Λ_r = R_r ∘ Φ_r`. The paper asserts the existence of the post-processing channel `R_r` without
constructing it, so `R_r` is a parameter; its output `M_k`, `k = 2^{27 r}`, is written on `27 r`
qubits (the paper's identification of the labels with `u, v ∈ {0,1}^{27r}`). The input is
`ℂ^k ⊗ ℂ^k ⊗ ℂ^{Q_r^{2r}}` (dimension `k² Q_r^{2r}`), with the `(u, v)` registers first. -/
def LambdaHat (r : ℕ)
    (R : Matrix (Fin r → Fin Mfin) (Fin r → Fin Mfin) ℂ →
      Matrix (Fin (27 * r) → Fin 2) (Fin (27 * r) → Fin 2) ℂ)
    (ρ : Matrix (((Fin (27 * r) → Fin 2) × (Fin (27 * r) → Fin 2)) ×
        (Fin r → ZMod (Qr r) × ZMod (Qr r)))
      (((Fin (27 * r) → Fin 2) × (Fin (27 * r) → Fin 2)) ×
        (Fin r → ZMod (Qr r) × ZMod (Qr r))) ℂ) :
    Matrix (Fin (27 * r) → Fin 2) (Fin (27 * r) → Fin 2) ℂ :=
  ∑ u, ∑ v, pauliQubits u v * R (PhiR r (fun a b => ρ ((u, v), a) ((u, v), b))) *
    (pauliQubits u v)ᴴ

end ExplicitSuperadd


