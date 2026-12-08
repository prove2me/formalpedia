-- Prove2me | Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
-- name    : ExplicitSuperadd_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:52.360231+00:00
-- url     : https://prove2.me/theorems/c893d0e8-f5f7-594f-998c-2863929f3f91
-- title:
--   Quantum channels, $\Phi^{\otimes m}$, conjugate channel $\overline\Phi$, $H_{\min}$, one-shot Holevo information $\chi_{\max}$, capacity $C(\Phi)$, $\|X\|_2$
-- statement:
--   Finite-dimensional quantum channels and their entropic quantities (nats throughout). A map $M_n\to M_k$ is a function on $n\times n$ complex matrices (index types $\iota,\kappa$ with $n=|\iota|$, $k=|\kappa|$).
--
--   - **Quantum channel**: $\Phi$ has a Kraus representation $\Phi(X)=\sum_i K_iXK_i^\dagger$ with $\sum_iK_i^\dagger K_i=I_n$ (completely positive and trace preserving).
--   - **Tensor power** on all (entangled) inputs: $\Phi^{\otimes m}(X)=\sum_{a,b}X_{ab}\bigotimes_{t=1}^m\Phi(E_{a_tb_t})$ on $(\mathbb C^n)^{\otimes m}$ ($E_{ab}$ the matrix units); for a linear $\Phi$ this is the linear map with $\Phi^{\otimes m}(A_1\otimes\cdots\otimes A_m)=\Phi(A_1)\otimes\cdots\otimes\Phi(A_m)$. The two-fold product $\Phi\otimes\Psi$ is the published `QFairEx.kronMap`, defined the same way.
--   - **Conjugate channel**: $\overline\Phi(X)=\overline{\Phi(\overline X)}$, conjugation entrywise in the computational bases (Supplement p. 2); its Kraus operators are the entrywise conjugates of those of $\Phi$.
--   - **Minimum output entropy**: $H_{\min}(\Phi)=\min_{\rho\in S_n}H(\Phi(\rho))$ over all density matrices, $H(\sigma)=-\operatorname{Tr}\sigma\log\sigma$ (natural log).
--   - **One-shot Holevo information**: $\chi_{\max}(\Phi)=\sup\big[H(\sum_xp_x\Phi(\rho_x))-\sum_xp_xH(\Phi(\rho_x))\big]$ over finite ensembles $\{p_x,\rho_x\}$ of density matrices.
--   - **Classical capacity** (Eq. (1)): $C$ is the classical capacity of $\Phi$ when $\frac1m\chi_{\max}(\Phi^{\otimes m})\to C$ as $m\to\infty$.
--   - **Hilbert–Schmidt norm**: $\|X\|_2=(\operatorname{Tr}X^\dagger X)^{1/2}=(\sum_{ij}|X_{ij}|^2)^{1/2}$ (unnormalized).
--
--   **Formalization Note** $H_{\min}$ is a real `sInf` of the output entropies of density matrices (nonempty, bounded below by $0$ for a channel; the minimum is attained by compactness). $\chi_{\max}$ is a real `sSup` of Holevo quantities; for a channel the set is nonempty and bounded above by $\log k$, so the `sSup` is the supremum. $\chi_{\max}$ is the Holevo formula, which the paper takes from [1, 2] as the operational one-shot rate.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Eq. (1), p. 1 (PDF 1); Supplement p. 1 (PDF 6), p. 2 (PDF 7)

import Mathlib
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

/-!
# Quantum channels, minimum output entropy and one-shot Holevo information

H.-C. Cheng, B. Lovitz and P. Wu, *Explicit channels with unbounded gains in classical
communication using entangled inputs*, arXiv:2609.26743v2, p. 1 (Eq. (1)) and Supplement p. 1.

A map `M_n → M_k` is a function `Matrix ι ι ℂ → Matrix κ κ ℂ` on finite index types (`n = |ι|`,
`k = |κ|`). Entropies are `WolfAreaLaw.entropy` (natural logarithm, `0 log 0 = 0`), density
matrices are `SuperaddPerm.IsDensity` (both published).
-/

noncomputable section

namespace ExplicitSuperadd

open Matrix

/-- `Φ : M_n → M_k` is a quantum channel (completely positive and trace preserving): it has a Kraus
representation `Φ(X) = ∑ᵢ Kᵢ X Kᵢ†` with `∑ᵢ Kᵢ† Kᵢ = I_n`. -/
def IsChannel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix κ ι ℂ),
    ∑ i, (K i)ᴴ * K i = 1 ∧ ∀ X, Φ X = ∑ i, K i * X * (K i)ᴴ

/-- The `m`-fold tensor power `Φ^{⊗m} : M_n^{⊗m} → M_k^{⊗m}` (the two-fold `Φ ⊗ Ψ` on
entangled inputs is the published `QFairEx.kronMap`) on `(ℂ^n)^{⊗m} ≅ ℂ^{ι^m}`:
`Φ^{⊗m}(X) = ∑_{a,b} X_{ab} ⨂_t Φ(E_{a_t b_t})`. -/
def chanPow {ι κ : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (X : Matrix (Fin m → ι) (Fin m → ι) ℂ) : Matrix (Fin m → κ) (Fin m → κ) ℂ :=
  fun i j => ∑ a, ∑ b, X a b * ∏ t, Φ (Matrix.single (a t) (b t) 1) (i t) (j t)

/-- The conjugate channel `Φ̄(X) = conj(Φ(conj X))`, conjugation entrywise in the computational
bases (Supplement p. 2); its Kraus operators are the entrywise conjugates of those of `Φ`. -/
def chanConj {ι κ : Type*} (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    Matrix κ κ ℂ :=
  (Φ (X.map (starRingEnd ℂ))).map (starRingEnd ℂ)

/-- The minimum output entropy `Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ))` over all (mixed) density matrices
(Supplement p. 1), in nats. -/
def hmin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ :=
  sInf ((fun ρ => WolfAreaLaw.entropy (Φ ρ)) '' {ρ | SuperaddPerm.IsDensity ρ})

/-- The Holevo quantity of the ensemble `{p_x, ρ_x}` through `Φ`:
`H(∑ₓ pₓ Φ(ρₓ)) − ∑ₓ pₓ H(Φ(ρₓ))` (nats). -/
def holevoQ {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) {m : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix ι ι ℂ) : ℝ :=
  WolfAreaLaw.entropy (∑ x, (p x : ℂ) • Φ (ρ x)) - ∑ x, p x * WolfAreaLaw.entropy (Φ (ρ x))

/-- The one-shot Holevo information `χmax(Φ) = sup_{p_x, ρ_x} [H(∑ pₓ Φ(ρₓ)) − ∑ pₓ H(Φ(ρₓ))]`,
the supremum over all finite ensembles of density matrices (nats). For a channel the set is
nonempty and bounded above by `log k`. -/
def chiMax {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ :=
  sSup {c | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix ι ι ℂ),
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ (∀ x, SuperaddPerm.IsDensity (ρ x)) ∧ c = holevoQ Φ p ρ}

/-- `C` is the classical capacity of `Φ` (Eq. (1)): `(1/m) χmax(Φ^{⊗m}) → C` as `m → ∞`. -/
def IsClassicalCapacity {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (C : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ => chiMax (chanPow m Φ) / m) Filter.atTop (nhds C)

/-- The unnormalized Hilbert–Schmidt norm `‖X‖₂ = (Tr X†X)^{1/2} = (∑ |X_{ij}|²)^{1/2}`. -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

end ExplicitSuperadd


