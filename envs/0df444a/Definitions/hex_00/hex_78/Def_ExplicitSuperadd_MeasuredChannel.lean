-- Prove2me | Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
-- name    : ExplicitSuperadd_MeasuredChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:30.316598+00:00
-- url     : https://prove2.me/theorems/00787a44-bf5e-5a39-8ced-7c6c0d3c67f0
-- title:
--   The channel $\Phi^{(k)}_{n,H}$ (24), $\Phi_0$ (4), $A(W)$, zero-diagonal Hermitian $W$, the set $\mathcal W_k$, the operator $F$ and $H=\sqrt\gamma(I_n+F)^{-1/2}$
-- statement:
--   Let $U_1,\dots,U_k\in M_n$ (indexed by a label set of size $k$) and $H\in M_n$.
--
--   - The channel of Eq. (24) (= Eq. (3)): $\Phi^{(k)}_{n,H}(\rho)=\frac1k\sum_{I,J}\big[\operatorname{Tr}(U_IH\rho HU_J^\dagger)+\delta_{IJ}\operatorname{Tr}((I_n-H^2)\rho)\big]|I\rangle\langle J|$ (the paper writes $G^2$ with $G=(I_n-H^2)^{1/2}$).
--   - $\Phi_0(\rho)=\frac1k\sum_{I,J}\operatorname{Tr}(U_I\rho U_J^\dagger)|I\rangle\langle J|$ (Eq. (4)).
--   - $W\in M_k$ is **zero-diagonal Hermitian** if $W=W^\dagger$ and $W_{II}=0$ for all $I$; $A(W)=\sum_{I\ne J}W_{IJ}U_I^\dagger U_J$ (Eq. (25)).
--   - $\mathcal W_k=\{W=W^\dagger\in M_k: W_{II}=0,\ W_{IJ}\in\mathbb Z+i\mathbb Z,\ 0<\operatorname{Tr}(W^2)\le C_1k^2\}$ (Eq. (13)), a finite set.
--   - $F=\sum_{V\in\mathcal W_k}\big(A(V)/(C_2k)\big)^{2L}$ (Eq. (14)) and $H=\sqrt\gamma\,(I_n+F)^{-1/2}$, i.e. $H^2=\gamma(I_n+F)^{-1}$ (Eq. (6); Supplement p. 5).
--
--   **Formalization Note** The sum over $\mathcal W_k$ is a `finsum`, which is the ordinary sum because $\mathcal W_k$ is finite (each of the $k(k-1)$ real integer coordinates is bounded by $\sqrt{C_1}k$). $(I_n+F)^{-1/2}$ is the spectral calculus of the Hermitian matrix $I_n+F$ applied to $x\mapsto\sqrt\gamma/\sqrt x$.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Eqs. (3)-(4), (6), (13)-(14), pp. 2-3 (PDF 2-3); Supplement Eqs. (24)-(25), p. 1 (PDF 6) and p. 5 (PDF 10)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels

/-!
# The channel `Φ^{(k)}_{n,H}`, the operator `A(W)`, the set `W_k`, `F` and `H`

H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2: Eqs. (3)-(4) (p. 2), (13)-(14) (p. 3);
Supplement Eqs. (24)-(25) (p. 1) and the standing definitions of p. 5.

The unitaries are a family `U : κ → M_n` indexed by the labels `κ` (`k = |κ|`), acting on
`ℂ^ι` (`n = |ι|`).
-/

noncomputable section

namespace ExplicitSuperadd

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `W ∈ M_k` is zero-diagonal Hermitian: `W = W†` and `W_{II} = 0` for every `I`. -/
def IsZeroDiagHerm (W : Matrix κ κ ℂ) : Prop :=
  W.IsHermitian ∧ ∀ I, W I I = 0

/-- The channel of Eq. (24) (= Eq. (3)):
`Φ^{(k)}_{n,H}(ρ) = (1/k) ∑_{I,J} [Tr(U_I H ρ H U_J†) + δ_{IJ} Tr((I_n − H²)ρ)] |I⟩⟨J|`
(here `G² = I_n − H²`). -/
def chanPhi (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun I J => (Fintype.card κ : ℂ)⁻¹ *
    ((U I * H * ρ * H * (U J)ᴴ).trace + if I = J then ((1 - H * H) * ρ).trace else 0)

/-- `Φ₀(ρ) = (1/k) ∑_{I,J} Tr(U_I ρ U_J†) |I⟩⟨J|` (Eq. (4)), the complementary channel of the
uniform mixed-unitary channel `ρ ↦ (1/k) ∑_I U_I ρ U_I†`. -/
def phi0 (U : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun I J => (Fintype.card κ : ℂ)⁻¹ * (U I * ρ * (U J)ᴴ).trace

/-- `A(W) = ∑_{I ≠ J} W_{IJ} U_I† U_J` (Eq. (25); Eq. (14)). -/
def opA (U : κ → Matrix ι ι ℂ) (W : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ∑ I, ∑ J, if I = J then 0 else W I J • ((U I)ᴴ * U J)

/-- `W_k = {W = W† ∈ M_k : W_{II} = 0, W_{IJ} ∈ ℤ + iℤ, 0 < Tr(W²) ≤ C₁ k²}` (Eq. (13)); a finite
set. -/
def Wset (κ : Type*) [Fintype κ] (C1 : ℝ) : Set (Matrix κ κ ℂ) :=
  {W | W.IsHermitian ∧ (∀ I, W I I = 0) ∧
    (∀ I J, ∃ a b : ℤ, W I J = (a : ℂ) + (b : ℂ) * Complex.I) ∧
    0 < (W * W).trace.re ∧ (W * W).trace.re ≤ C1 * (Fintype.card κ : ℝ) ^ 2}

/-- `F = ∑_{V ∈ W_k} (A(V)/(C₂ k))^{2L}` (Eq. (14)), a finite sum over the finite set `W_k`
(written as `finsum`). -/
def Fop (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) : Matrix ι ι ℂ :=
  ∑ᶠ (V : Matrix κ κ ℂ) (_ : V ∈ Wset κ C1),
    ((((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V) ^ (2 * L)

/-- The measurement operator `H = √γ (I_n + F)^{-1/2}` (Supplement p. 5; `H² = γ(I_n + F)^{-1}`,
Eq. (6)), by the spectral calculus of the Hermitian matrix `I_n + F`. -/
def Hop (γ : ℝ) (F : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  SuperaddPerm.hermFun (fun x => Real.sqrt γ * (Real.sqrt x)⁻¹) (1 + F)

end ExplicitSuperadd


