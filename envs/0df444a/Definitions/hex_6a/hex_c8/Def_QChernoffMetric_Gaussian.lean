-- Prove2me | Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian
-- name    : QChernoffMetric_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:51:39.673502+00:00
-- url     : https://prove2.me/theorems/6ac8a7ae-78c0-5966-9ad8-82a2a24edbb0
-- title:
--   Single-mode Fock space, displacement and squeezing unitaries, thermal and Gaussian states $\rho(\beta,\xi,r,\phi)$, operator powers, traces, $Q$, fidelity, and the quadratic forms (100), (102)
-- statement:
--   The Fock space $\ell^2(\mathbb N)$ with basis $|n\rangle$ and $a|n\rangle=\sqrt n|n-1\rangle$. $\mathcal D(u)$ is a unitary with $a\mathcal D=\mathcal D(a+(u_1+iu_2)/\sqrt2)$ (the Heisenberg action of $\exp[i(u_2\hat q-u_1\hat p)]$, $\hat q=(a+a^\dagger)/\sqrt2$, $\hat p=(a-a^\dagger)/(i\sqrt2)$), $\mathcal S(r,\phi)$ a unitary with $a\mathcal S=\mathcal S(a\cosh r-e^{-2i\phi}a^\dagger\sinh r)$, both imposed through Fock matrix elements and fixed up to a phase; the sign of $\phi$ is the one for which $\mathcal S^\dagger\rho_\beta\mathcal S$ has covariance matrix $\gamma_\beta O_\phi D_{2r}O_\phi^t$ (Eq. (87)). $\rho_\beta=(1-e^{-\beta})\sum_ne^{-\beta n}|n\rangle\langle n|$, $\rho(\beta,\xi,r,\phi)=\mathcal D(\xi)^\dagger\mathcal S(r,\phi)^\dagger\rho_\beta\mathcal S(r,\phi)\mathcal D(\xi)$ (Eq. (86)). $A^s$ and $\sqrt A$ by the continuous functional calculus, $\mathrm{tr}A=\sum_n\langle n|A|n\rangle$, $Q_s$, $Q=\inf_{s\in[0,1]}Q_s$, the squared fidelity. $\gamma_\beta=\coth(\beta/2)$, $N_{\beta,s}=(1-e^{-\beta})^s/(1-e^{-\beta s})$, $D_r$, $O_\phi$, $S_{r,\phi}=O_\phi D_rO_\phi^t$, $A=S_{r,\phi}S_{r,\phi}^t$, $\delta^tM^{-1}\delta$; the quadratic forms of Eqs. (100) and (102) in the direction $(d\beta,dq,dp,dr,d\phi)$ with $(dq_\phi,dp_\phi)=(dq,dp)O_\phi$, the Gram matrix of a quadratic form on $\mathbb R^5$, and the shifted state $\rho(\beta-t\,d\beta,\xi-t(dq,dp),r-t\,dr,\phi-t\,d\phi)$.
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, pp. 14-15 (Sec. VII, Eqs. (84)-(102))

import Mathlib

/-!
# Single-mode Gaussian states on the Fock space and their quantum Chernoff quantities

Calsamiglia et al., arXiv:0708.2343v2, pp. 14-15 (Sec. VII, Eqs. (84)-(102)).

* `Fock = ℓ²(ℕ)` with orthonormal Fock basis `ket n = |n⟩`; `matEl A m n = ⟨m|A|n⟩`. The
  annihilation operator acts as `a|n⟩ = √n |n−1⟩`, so `⟨m|aX|n⟩ = √(m+1)⟨m+1|X|n⟩`,
  `⟨m|Xa|n⟩ = √n⟨m|X|n−1⟩`, `⟨m|Xa†|n⟩ = √(n+1)⟨m|X|n+1⟩`; `q̂ = (a + a†)/√2`, `p̂ = (a − a†)/(i√2)`.
* `IsDisplacementOp D u`: `D` is unitary and `a D = D (a + α)` on the Fock basis (matrix elements),
  `α = (u₁ + i u₂)/√2`; equivalently `D†q̂D = q̂ + u₁`, `D†p̂D = p̂ + u₂`, the Heisenberg relations of
  `D(u) = exp[i(u₂q̂ − u₁p̂)]` (Eq. (84)). By irreducibility of the canonical commutation relations
  they fix `D(u)` up to a phase, which cancels in every state below.
* `IsSqueezeOp S r φ`: `S` is unitary and `a S = S (a cosh r − e^{−2iφ} a† sinh r)` on the Fock basis,
  the Heisenberg relation of `exp[(r/2)(e^{2iφ}a² − e^{−2iφ}(a†)²)]`. The sign of `φ` is the one for
  which the state `S†ρ_βS` has covariance matrix `γ_β O_φ D_{2r} O_φᵗ` as stated in Eq. (87): the
  operator printed in the text, `exp[(r/2)(e^{−2iφ}a² − e^{2iφ}(a†)²)]`, gives `γ_β O_{−φ} D_{2r} O_{−φ}ᵗ`
  (a sign slip between Eqs. (86) and (87) of the source; declared in the theorems).
* `dispOp u`, `squeezeOp r φ`: a choice of such unitaries (`Classical.epsilon`); their existence
  is asserted in the goal `eq_91`.
* `thermal β = (1 − e^{−β}) Σₙ e^{−βn}|n⟩⟨n|` (norm-convergent sum); `gaussState β ξ r φ =
  D(ξ)† S(r,φ)† ρ_β S(r,φ) D(ξ)` (Eq. (86)).
* `opPow A s = A^s` (functional calculus, `x ↦ (Re x)^s`; for a positive operator this is the usual
  power), `opSqrt`, `opTrace A = Σₙ ⟨n|A|n⟩`, `QsOp`, `QchernOp = inf_{s∈[0,1]} Re tr(ρ₀^sρ₁^{1−s})`,
  `fidOp` the squared fidelity.
* `gammaB β = coth(β/2)` (`γ_β`), `Nfac β s = (1 − e^{−β})^s/(1 − e^{−βs})` (Eq. (89)),
  `Dr r = diag(e^r, e^{−r})`, `Ophi φ = [[cos φ, sin φ], [−sin φ, cos φ]]`,
  `Ssymp r φ = O_φ D_r O_φᵗ`, `Amat r φ = S_{r,φ}S_{r,φ}ᵗ` (Eq. (87)), `quadInv M δ = δᵗM⁻¹δ`.
* `gaussQCForm β r φ v` and `gaussCCForm β r φ v`: the quadratic forms on the right of Eqs. (100)
  and (102) in the direction `v = (dβ, dq, dp, dr, dφ)`, with `(dq_φ, dp_φ) = (dq, dp)O_φ`;
  `gram5` the Gram matrix of a quadratic form on `ℝ⁵` (polarization).
-/

noncomputable section

namespace QChernoffMetric

open Matrix

/-- The one-mode Fock space `ℓ²(ℕ)`. -/
abbrev Fock := lp (fun _ : ℕ => ℂ) 2

/-- Bounded operators on the Fock space. -/
abbrev BOp := Fock →L[ℂ] Fock

/-- Fock basis vector `|n⟩`. -/
def ket (n : ℕ) : Fock := lp.single 2 n (1 : ℂ)

/-- Matrix element `⟨m|A|n⟩`. -/
def matEl (A : BOp) (m n : ℕ) : ℂ := inner ℂ (ket m) (A (ket n))

/-- `|x⟩⟨y|`. -/
def outerOp (x y : Fock) : BOp := (innerSL ℂ y).smulRight x

/-- Displacement operator `D(u) = exp[i(u₂q̂ − u₁p̂)]`, characterized by unitarity and
`a D = D (a + (u₁ + i u₂)/√2)` on the Fock basis. -/
def IsDisplacementOp (D : BOp) (u : Fin 2 → ℝ) : Prop :=
  D ∈ unitary BOp ∧ ∀ m n : ℕ,
    (Real.sqrt (m + 1) : ℂ) * matEl D (m + 1) n =
      (Real.sqrt n : ℂ) * matEl D m (n - 1) +
        ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) / (Real.sqrt 2 : ℂ) * matEl D m n

/-- Squeezing operator `S(r, φ)`, characterized by unitarity and
`a S = S (a cosh r − e^{−2iφ} a† sinh r)` on the Fock basis. -/
def IsSqueezeOp (S : BOp) (r φ : ℝ) : Prop :=
  S ∈ unitary BOp ∧ ∀ m n : ℕ,
    (Real.sqrt (m + 1) : ℂ) * matEl S (m + 1) n =
      (Real.cosh r : ℂ) * (Real.sqrt n : ℂ) * matEl S m (n - 1) -
        Complex.exp (-2 * Complex.I * (φ : ℂ)) * (Real.sinh r : ℂ) *
          (Real.sqrt (n + 1) : ℂ) * matEl S m (n + 1)

/-- A displacement operator `D(u)` (chosen; unique up to a phase). -/
def dispOp (u : Fin 2 → ℝ) : BOp := Classical.epsilon (fun D => IsDisplacementOp D u)

/-- A squeezing operator `S(r, φ)` (chosen; unique up to a phase). -/
def squeezeOp (r φ : ℝ) : BOp := Classical.epsilon (fun S => IsSqueezeOp S r φ)

/-- Thermal state `ρ_β = (1 − e^{−β}) Σₙ e^{−βn}|n⟩⟨n|`. -/
def thermal (β : ℝ) : BOp :=
  ∑' n : ℕ, (((1 - Real.exp (-β)) * Real.exp (-β * n) : ℝ) : ℂ) • outerOp (ket n) (ket n)

/-- Gaussian state `ρ(β, ξ, r, φ) = D(ξ)† S(r,φ)† ρ_β S(r,φ) D(ξ)` (Eq. (86)). -/
def gaussState (β : ℝ) (ξ : Fin 2 → ℝ) (r φ : ℝ) : BOp :=
  star (dispOp ξ) * star (squeezeOp r φ) * thermal β * squeezeOp r φ * dispOp ξ

/-- Power `A^s` by the functional calculus (`x ↦ (Re x)^s`). -/
def opPow (A : BOp) (s : ℝ) : BOp := cfc (fun z : ℂ => ((z.re ^ s : ℝ) : ℂ)) A

/-- Square root by the functional calculus. -/
def opSqrt (A : BOp) : BOp := cfc (fun z : ℂ => ((Real.sqrt z.re : ℝ) : ℂ)) A

/-- Trace `Σₙ ⟨n|A|n⟩`. -/
def opTrace (A : BOp) : ℂ := ∑' n : ℕ, matEl A n n

/-- `Q_s = Re tr(ρ₀^s ρ₁^{1−s})`. -/
def QsOp (ρ₀ ρ₁ : BOp) (s : ℝ) : ℝ := (opTrace (opPow ρ₀ s * opPow ρ₁ (1 - s))).re

/-- Quantum Chernoff coefficient `inf_{s ∈ [0,1]} Q_s`. -/
def QchernOp (ρ₀ ρ₁ : BOp) : ℝ := ⨅ s : Set.Icc (0 : ℝ) 1, QsOp ρ₀ ρ₁ s

/-- Squared fidelity `(tr √(√ρ₀ ρ₁ √ρ₀))²`. -/
def fidOp (ρ₀ ρ₁ : BOp) : ℝ := ((opTrace (opSqrt (opSqrt ρ₀ * ρ₁ * opSqrt ρ₀))).re) ^ 2

/-- `γ_β = coth(β/2)`. -/
def gammaB (β : ℝ) : ℝ := 1 / Real.tanh (β / 2)

/-- `N_{β,s} = (1 − e^{−β})^s/(1 − e^{−βs})` (Eq. (89)). -/
def Nfac (β s : ℝ) : ℝ := (1 - Real.exp (-β)) ^ s / (1 - Real.exp (-β * s))

/-- `D_r = diag(e^r, e^{−r})`. -/
def Dr (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp r, 0; 0, Real.exp (-r)]

/-- `O_φ = [[cos φ, sin φ], [−sin φ, cos φ]]`. -/
def Ophi (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ]

/-- `S_{r,φ} = O_φ D_r O_φᵗ` (Eq. (87)). -/
def Ssymp (r φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Ophi φ * Dr r * (Ophi φ)ᵀ

/-- `A = S_{r,φ} S_{r,φ}ᵗ`. -/
def Amat (r φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Ssymp r φ * (Ssymp r φ)ᵀ

/-- `δᵗ M⁻¹ δ`. -/
def quadInv (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : Fin 2 → ℝ) : ℝ := δ ⬝ᵥ (M⁻¹ *ᵥ δ)

/-- Rotated displacement differentials `(dq_φ, dp_φ) = (dq, dp) O_φ`. -/
def rotDisp (φ dq dp : ℝ) : Fin 2 → ℝ := vecMul ![dq, dp] (Ophi φ)

/-- Right side of Eq. (100) in the direction `v = (dβ, dq, dp, dr, dφ)`. -/
def gaussQCForm (β r φ : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  let w := rotDisp φ (v 1) (v 2)
  v 0 ^ 2 / (32 * Real.sinh (β / 2) ^ 2) + (v 3 ^ 2 + v 4 ^ 2 * Real.sinh (2 * r) ^ 2) / 2 +
    (Real.exp (-2 * r) * w 0 ^ 2 + Real.exp (2 * r) * w 1 ^ 2) / 2 * Real.tanh (β / 4)

/-- Right side of Eq. (102) in the direction `v = (dβ, dq, dp, dr, dφ)`. -/
def gaussCCForm (β r φ : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  let w := rotDisp φ (v 1) (v 2)
  v 0 ^ 2 / (32 * Real.sinh (β / 2) ^ 2) +
    (Real.exp (-2 * r) * w 0 ^ 2 + Real.exp (2 * r) * w 1 ^ 2) / 4 * Real.tanh (β / 2) +
    (v 3 ^ 2 + v 4 ^ 2 * Real.sinh (2 * r) ^ 2) / 4 * (1 + 1 / Real.cosh β)

/-- Gram matrix of a quadratic form on `ℝ⁵` (polarization on the coordinate basis). -/
def gram5 (q : (Fin 5 → ℝ) → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun a b => (q (Pi.single a 1 + Pi.single b 1) - q (Pi.single a 1) - q (Pi.single b 1)) / 2

/-- The parameter point `(β, ξ, r, φ)` moved by `−t·v`, `v = (dβ, dq, dp, dr, dφ)`. -/
def gaussShift (β : ℝ) (ξ : Fin 2 → ℝ) (r φ t : ℝ) (v : Fin 5 → ℝ) : BOp :=
  gaussState (β - t * v 0) ![ξ 0 - t * v 1, ξ 1 - t * v 2] (r - t * v 3) (φ - t * v 4)

end QChernoffMetric


