-- Prove2me | Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
-- name    : QChernoffMetric_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:51:35.18111+00:00
-- url     : https://prove2.me/theorems/69f90d14-beab-53ba-b95d-920152ba5bce
-- title:
--   Density matrices, matrix powers, the quantum Chernoff coefficient $Q$ and $D_{QC}$, squared fidelity, POVMs, $D_{CC}$ and the Helstrom error
-- statement:
--   For complex $d\times d$ matrices: a density matrix is positive semidefinite with trace 1; $A^s=\mathrm{cfc}(x\mapsto x^s)(A)$ (Hermitian functional calculus, $0^0=1$), $\sqrt A$ likewise. $Q_s(\rho_0,\rho_1)=\mathrm{Re}\,\mathrm{tr}(\rho_0^s\rho_1^{1-s})$ and $Q(\rho_0,\rho_1)=\inf_{s\in[0,1]}Q_s$ (Eq. (14); infimum, footnote 3); $D_{QC}=-\log Q\in(-\infty,+\infty]$ with $+\infty$ when $Q=0$ (Eq. (27)). $F(\rho_0,\rho_1)=(\mathrm{tr}\sqrt{\sqrt{\rho_0}\rho_1\sqrt{\rho_0}})^2$ (squared fidelity, Eq. (21)). A POVM with $M$ outcomes is a family of positive semidefinite $E_b$ with $\sum_bE_b=\mathbb 1$, $p(b)=\mathrm{Re}\,\mathrm{tr}(E_b\rho)$; the classical coefficient is $\inf_{s\in[0,1]}\sum_bp_0(b)^sp_1(b)^{1-s}$, $Q_{CC}$ its infimum over all POVMs with any finite number of outcomes and $D_{CC}=-\log Q_{CC}$ (Eq. (32)). $P_e$ is the infimum over two-outcome POVMs of $\tfrac12[\mathrm{tr}(\rho_0E_1)+\mathrm{tr}(\rho_1E_0)]$ (Eq. (9)). Also: $|\psi\rangle\langle\psi|$, $\|\psi\|^2$, $\langle\psi,\varphi\rangle$, the probability of an outcome string of $N$ independent repetitions, the right sides $\tfrac12\sum_{ij}|Y_{ij}|^2/(\sqrt{\lambda_i}+\sqrt{\lambda_j})^2$ of (47) and $\tfrac12\sum_{ij}|Y_{ij}|^2/(\lambda_i+\lambda_j)$ of (69), and eigendecompositions $\rho=U\mathrm{diag}(\lambda)U^\dagger$.
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, pp. 2-9 (Eqs. (1), (3), (9), (14), (21), (27), (31), (32), (47), (69))

import Mathlib

/-!
# Density matrices, the quantum Chernoff coefficient, fidelity and the local Chernoff measure

Calsamiglia, Muñoz-Tapia, Masanes, Acín, Bagan, *The quantum Chernoff bound as a measure of
distinguishability between density matrices: application to qubit and Gaussian states*,
arXiv:0708.2343v2, pp. 2-8 (Eqs. (1), (3), (9), (14), (21), (27), (31), (32), (47), (69)).

* `Mat d`: complex `d × d` matrices; `IsDensity ρ`: positive semidefinite with trace `1`.
* `mpow A s = A^s := cfc (x ↦ x ^ s) A` (real power through the Hermitian functional calculus;
  Mathlib's `0 ^ 0 = 1`, so `A ^ 0 = 1` and `0 ^ s = 0` for `s > 0`). `msqrt A = cfc √· A`.
* `Qs ρ₀ ρ₁ s = Re tr(ρ₀^s ρ₁^{1−s})`; `Qchern ρ₀ ρ₁ = inf_{s ∈ [0,1]} Q_s` (Eq. (14); an
  infimum, footnote 3). `negLogE q ∈ EReal` is `−log q` for `q > 0` and `+∞` for `q ≤ 0`;
  `DQC = negLogE Qchern` (Eq. (27)).
* `fid ρ₀ ρ₁ = (Re tr √(√ρ₀ ρ₁ √ρ₀))²`, the **squared** fidelity of Eq. (21).
* `POVM d M`: `M` positive semidefinite effects summing to `𝟙`; `outcomeProb E ρ b = Re tr(E_b ρ)`;
  `stringProb E ρ b = Πₖ p(bₖ)` for `N` independent repetitions.
* `classicalQ p₀ p₁ = inf_{s ∈ [0,1]} Σ_b p₀(b)^s p₁(b)^{1−s}` (Eqs. (1), (3));
  `QCC ρ₀ ρ₁ = inf` of it over **all** POVMs with any finite number `M` of outcomes, and
  `DCC = negLogE QCC` (Eq. (32)).
* `helstromErr ρ₀ ρ₁ = inf` over two-outcome POVMs of `½[Re tr(ρ₀E₁) + Re tr(ρ₁E₀)]` (Eq. (9)).
* `pureState ψ = |ψ⟩⟨ψ|`, `vnorm2 ψ = Σᵢ |ψᵢ|²`, `vinner ψ φ = Σᵢ conj(ψᵢ) φᵢ`.
* `wyForm λ Y = ½ Σᵢⱼ |Yᵢⱼ|²/(√λᵢ + √λⱼ)²` (right side of Eq. (47)) and
  `buresForm λ Y = ½ Σᵢⱼ |Yᵢⱼ|²/(λᵢ + λⱼ)` (right side of Eq. (69)), for `Y` the matrix of `dρ`
  in an eigenbasis of `ρ` with eigenvalues `λ`.
-/

noncomputable section

namespace QChernoffMetric

open Matrix
open scoped ComplexOrder

/-- Complex `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Density matrix: positive semidefinite with unit trace. -/
def IsDensity {d : ℕ} (ρ : Mat d) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Real power `A ^ s` through the Hermitian functional calculus (`0 ^ 0 = 1`). -/
def mpow {d : ℕ} (A : Mat d) (s : ℝ) : Mat d := cfc (fun x : ℝ => x ^ s) A

/-- Matrix square root `√A` (functional calculus). -/
def msqrt {d : ℕ} (A : Mat d) : Mat d := cfc Real.sqrt A

/-- `Q_s(ρ₀, ρ₁) = Re tr(ρ₀^s ρ₁^{1−s})`. -/
def Qs {d : ℕ} (ρ₀ ρ₁ : Mat d) (s : ℝ) : ℝ := (trace (mpow ρ₀ s * mpow ρ₁ (1 - s))).re

/-- Quantum Chernoff coefficient `Q = inf_{s ∈ [0,1]} tr(ρ₀^s ρ₁^{1−s})` (Eq. (14), footnote 3). -/
def Qchern {d : ℕ} (ρ₀ ρ₁ : Mat d) : ℝ := ⨅ s : Set.Icc (0 : ℝ) 1, Qs ρ₀ ρ₁ s

/-- `−log q` with value `+∞` when `q ≤ 0` (orthogonal supports). -/
def negLogE (q : ℝ) : EReal := if q ≤ 0 then ⊤ else ((-Real.log q : ℝ) : EReal)

/-- Quantum Chernoff measure `D_QC = −log Q` (Eq. (27)). -/
def DQC {d : ℕ} (ρ₀ ρ₁ : Mat d) : EReal := negLogE (Qchern ρ₀ ρ₁)

/-- Squared fidelity `F(ρ₀, ρ₁) = (tr √(√ρ₀ ρ₁ √ρ₀))²` (Eq. (21)). -/
def fid {d : ℕ} (ρ₀ ρ₁ : Mat d) : ℝ :=
  ((trace (msqrt (msqrt ρ₀ * ρ₁ * msqrt ρ₀))).re) ^ 2

/-- A POVM with `M` outcomes: positive semidefinite effects summing to the identity. -/
structure POVM (d M : ℕ) where
  /-- The effects `E_b`. -/
  E : Fin M → Mat d
  /-- Each effect is positive semidefinite. -/
  psd : ∀ b, (E b).PosSemidef
  /-- Completeness `Σ_b E_b = 𝟙`. -/
  sum_eq : ∑ b, E b = 1

/-- Outcome probability `p(b) = Re tr(E_b ρ)`. -/
def outcomeProb {d M : ℕ} (E : POVM d M) (ρ : Mat d) (b : Fin M) : ℝ :=
  (trace (E.E b * ρ)).re

/-- Classical Chernoff coefficient `inf_{s ∈ [0,1]} Σ_b p₀(b)^s p₁(b)^{1−s}` (Eqs. (1), (3)). -/
def classicalQ {M : ℕ} (p₀ p₁ : Fin M → ℝ) : ℝ :=
  ⨅ s : Set.Icc (0 : ℝ) 1, ∑ b, p₀ b ^ (s : ℝ) * p₁ b ^ (1 - (s : ℝ))

/-- Local coefficient: infimum of the classical Chernoff coefficient over all finite POVMs. -/
def QCC {d : ℕ} (ρ₀ ρ₁ : Mat d) : ℝ :=
  ⨅ E : (Σ M : ℕ, POVM d M), classicalQ (outcomeProb E.2 ρ₀) (outcomeProb E.2 ρ₁)

/-- Probability of the outcome string `b` of `N` independent repetitions of the POVM `E` on `ρ`. -/
def stringProb {d M N : ℕ} (E : POVM d M) (ρ : Mat d) (b : Fin N → Fin M) : ℝ :=
  ∏ k, outcomeProb E ρ (b k)

/-- Local (classical) Chernoff measure `D_CC = −log QCC` (Eq. (32)). -/
def DCC {d : ℕ} (ρ₀ ρ₁ : Mat d) : EReal := negLogE (QCC ρ₀ ρ₁)

/-- Minimal single-copy error probability with equal priors (Eq. (9)). -/
def helstromErr {d : ℕ} (ρ₀ ρ₁ : Mat d) : ℝ :=
  ⨅ E : POVM d 2, (1 / 2 : ℝ) * ((trace (ρ₀ * E.E 1)).re + (trace (ρ₁ * E.E 0)).re)

/-- `|ψ⟩⟨ψ|`. -/
def pureState {d : ℕ} (ψ : Fin d → ℂ) : Mat d := vecMulVec ψ (star ψ)

/-- `‖ψ‖² = Σᵢ |ψᵢ|²`. -/
def vnorm2 {d : ℕ} (ψ : Fin d → ℂ) : ℝ := ∑ i, ‖ψ i‖ ^ 2

/-- `⟨ψ, φ⟩ = Σᵢ conj(ψᵢ) φᵢ`. -/
def vinner {d : ℕ} (ψ φ : Fin d → ℂ) : ℂ := ∑ i, star (ψ i) * φ i

/-- Right side of Eq. (47): `½ Σᵢⱼ |Yᵢⱼ|²/(√λᵢ + √λⱼ)²`. -/
def wyForm {d : ℕ} (lam : Fin d → ℝ) (Y : Mat d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ‖Y i j‖ ^ 2 / (Real.sqrt (lam i) + Real.sqrt (lam j)) ^ 2

/-- Right side of Eq. (69) (Bures–Uhlmann): `½ Σᵢⱼ |Yᵢⱼ|²/(λᵢ + λⱼ)`. -/
def buresForm {d : ℕ} (lam : Fin d → ℝ) (Y : Mat d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ‖Y i j‖ ^ 2 / (lam i + lam j)

/-- `diag(λ)` as a complex matrix. -/
def diagR {d : ℕ} (lam : Fin d → ℝ) : Mat d := diagonal (fun i => (lam i : ℂ))

/-- `ρ = U diag(λ) U†` is an eigendecomposition with unitary `U`. -/
def IsEigendecomp {d : ℕ} (ρ U : Mat d) (lam : Fin d → ℝ) : Prop :=
  U ∈ unitaryGroup (Fin d) ℂ ∧ ρ = U * diagR lam * Uᴴ

end QChernoffMetric


