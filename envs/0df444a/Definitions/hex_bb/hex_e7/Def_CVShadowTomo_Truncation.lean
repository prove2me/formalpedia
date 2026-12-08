-- Prove2me | Definitions.hex_bb.hex_e7.Def_CVShadowTomo_Truncation
-- name    : CVShadowTomo_Truncation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:46.061614+00:00
-- url     : https://prove2.me/theorems/bbe77de2-1907-5751-aef2-3265a92e8440
-- title:
--   Fock truncations $\mathcal P_M$ (72), cutoffs $\xi_{\eta,R}$ (75), $\tilde Z_{\mathbf n_1\mathbf n_2}$ (74), $\tilde{\mathcal P}_M$ (73), $\delta_0$ (77), $\Gamma(N,x)$ (132)
-- statement:
--   - $\mathcal P_M(T)=\sum_{\mathbf n_1,\mathbf n_2\in\{0..M\}^m}\langle\mathbf n_1|T|\mathbf n_2\rangle|\mathbf n_1\rangle\langle\mathbf n_2|=P_MTP_M$ (72).
--   - A **cutoff** $\xi_{\eta,R}:\mathbb R^2\to[0,1]$ is smooth ($C^\infty$) with $\xi(z)=1$ for $\|z\|\le\eta$ and $\xi(z)=0$ for $\|z\|\ge R$ (75), $\|\cdot\|$ Euclidean.
--   - $\tilde\chi_{\mathbf n_1\mathbf n_2}(u)=\chi_{|\mathbf n_1\rangle\langle\mathbf n_2|}(u)\prod_j\xi_{\eta,R}(u^{(j)})$ and $\tilde Z_{\mathbf n_1\mathbf n_2}$ the operator with this characteristic function (74).
--   - $\tilde{\mathcal P}_M(T)=\sum_{\mathbf n_1,\mathbf n_2\in\{0..M\}^m}\operatorname{Tr}[\tilde Z_{\mathbf n_2\mathbf n_1}T]|\mathbf n_1\rangle\langle\mathbf n_2|$ (73).
--   - $\delta_0(\eta,M,\alpha,m)=(mM+1)^{2\alpha}(M+1)^m3^{mM}e^{-\frac m4\eta^2}\big(\sum_{p=0}^{2M}\frac{\eta^{2p}}{2^pp!}\big)^{m/2}$ (77).
--   - The upper incomplete Gamma function $\Gamma(N,x)=\int_x^\infty ds\,e^{-s}s^{N-1}$ (132).
--
--   **Formalization Note** Every statement that uses $\tilde{\mathcal P}_M$ quantifies over all cutoffs $\xi_{\eta,R}$ with (75); the paper fixes one such function without specifying it.
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Section IV-A, p. 11, Eqs. (72)-(77); Appendix, p. 26, (132)

import Mathlib
import Definitions.hex_b8.hex_ee.Def_CVShadowTomo_PhaseSpace

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

/-!
# Fock truncations `𝒫_M`, smoothed truncations `𝒫̃_M` and the error function `δ₀`

Becker, Datta, Lami, Rouzé, arXiv:2211.07578v2, Section IV-A, p. 11, Eqs. (72)-(77), and the
Appendix, pp. 26-27, Eqs. (131)-(132).
-/

/-- `n ∈ {0, …, M}^ι`. -/
def InBox {ι : Type} (M : ℕ) (n : Occ ι) : Prop := ∀ j, n j ≤ M

instance {ι : Type} [Fintype ι] (M : ℕ) (n : Occ ι) : Decidable (InBox M n) := by
  unfold InBox; infer_instance

/-- The Fock truncation `𝒫_M(T) = Σ_{n₁,n₂ ∈ {0..M}^m} ⟨n₁|T|n₂⟩ |n₁⟩⟨n₂| = P_M T P_M` (72). -/
def truncP {ι : Type} [Fintype ι] (M : ℕ) (T : Op ι) : Op ι :=
  fun n n' => if InBox M n ∧ InBox M n' then T n n' else 0

/-- `ξ_{η,R} : ℝ² → [0, 1]` is a smooth cutoff with (75): `ξ(z) = 1` for `‖z‖ ≤ η` and `ξ(z) = 0`
for `‖z‖ ≥ R` (Euclidean norm on `ℝ²`). -/
def IsCutoff (η R : ℝ) (ξ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ (∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1) ∧
    (∀ z : ℝ × ℝ, Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ η → ξ z = 1) ∧
    (∀ z : ℝ × ℝ, R ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) → ξ z = 0)

/-- The smoothed characteristic function (74):
`χ̃_{n₁n₂}(u) = χ_{|n₁⟩⟨n₂|}(u) Π_j ξ_{η,R}(u^{(j)})`, `u^{(j)} = (u_j, u_{j+m})`. -/
def chiTilde {ι : Type} [Fintype ι] (ξ : ℝ × ℝ → ℝ) (n₁ n₂ : Occ ι) (u : Phase ι) : ℂ :=
  charFn (dyad n₁ n₂) u * ∏ j, (ξ (u (Sum.inl j), u (Sum.inr j)) : ℂ)

/-- The Schwartz operator `Z̃_{n₁n₂}` with characteristic function `χ̃_{n₁n₂}` (74). -/
def zTilde {ι : Type} [Fintype ι] (ξ : ℝ × ℝ → ℝ) (n₁ n₂ : Occ ι) : Op ι :=
  ofChar (chiTilde ξ n₁ n₂)

/-- The smoothed truncation `𝒫̃_M(T) = Σ_{n₁,n₂ ∈ {0..M}^m} Tr[Z̃_{n₂n₁} T] |n₁⟩⟨n₂|` (73). -/
def truncPTilde {ι : Type} [Fintype ι] (ξ : ℝ × ℝ → ℝ) (M : ℕ) (T : Op ι) : Op ι :=
  fun n₁ n₂ => if InBox M n₁ ∧ InBox M n₂ then opTrace (opMul (zTilde ξ n₂ n₁) T) else 0

/-- `δ₀(η, M, α, m) = (mM+1)^{2α} (M+1)^m 3^{mM} e^{−(m/4)η²} (Σ_{p=0}^{2M} η^{2p}/(2^p p!))^{m/2}`
(77). -/
def delta0 (η : ℝ) (M : ℕ) (α : ℝ) (m : ℕ) : ℝ :=
  ((m * M + 1 : ℕ) : ℝ) ^ (2 * α) * ((M + 1 : ℕ) : ℝ) ^ m * (3 : ℝ) ^ (m * M) *
    Real.exp (-((m : ℝ) / 4) * η ^ 2) *
    (∑ p ∈ Finset.range (2 * M + 1), η ^ (2 * p) / (2 ^ p * (Nat.factorial p : ℝ))) ^ ((m : ℝ) / 2)

/-- The upper incomplete Gamma function `Γ(N, x) = ∫_x^∞ e^{−s} s^{N−1} ds` (132). -/
def upperGamma (N x : ℝ) : ℝ := ∫ s in Set.Ioi x, Real.exp (-s) * s ^ (N - 1)

end CVShadowTomo


