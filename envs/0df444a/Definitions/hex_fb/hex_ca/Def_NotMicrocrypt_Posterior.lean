-- Prove2me | Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior
-- name    : NotMicrocrypt_Posterior
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:41.083951+00:00
-- url     : https://prove2.me/theorems/fbca0d86-0e79-51da-93f5-4eb75f960fd0
-- title:
--   Posterior-sampling error (Definition A.1), the posterior learner and the parameters of Corollary A.4
-- statement:
--   - **Definition A.1.** `Post` (a Markov kernel) has posterior-sampling error at most $\tau$ for the finite joint law $J$ of $(V,Y)$ when $\mathrm{TV}((Y,\mathrm{Post}(Y)),(Y,V))\le\tau$.
--   - $S_k=R_{\psi_k,p_k}$, as in (54).
--   - The ideal joint laws of $(K,X)$, with $X\mid K=k\sim p_k^{\otimes s_1}$, and of $(K,Z)$, with $Z\mid K=k\sim S_k^{\otimes s_2}$.
--   - **Posterior learner** (pp. 53-54): the exact joint law of $(K,K')$, where $K\sim\pi$, $A=\mathrm{Post}_1(X)$, and the transcript $\tilde Z$ consists of $s_2$ i.i.d. outcomes of $M$ on $|\psi_K\rangle\langle\psi_K|\otimes\rho_A$. Here $a\mapsto\rho_a$ is the reference preparation, and $K'=\mathrm{Post}_2(\tilde Z)$.
--   - **Corollary A.4 parameters** (65)-(69): $A_0$, $s_2$, $\gamma$, $s_1$, $\zeta$.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Definition A.1, p. 52; pp. 53-54; Corollary A.4, p. 56

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

/-!
# Posterior sampling and the posterior learner (Appendix A)

Gulati, Khurana, Tomer, *How Not to Build Microcrypt*, arXiv:2609.30253v1, App. A, pp. 52-56.

Definition A.1 (p. 52): "Let (V, Y) ∼ J be a finite joint distribution. A randomized procedure Post
that takes input Y has posterior-sampling error at most τ for J if
TV((Y, Post(Y)), (Y, V)) ≤ τ."

The posterior learning algorithm (pp. 53-54): "Fix positive integers s1, s2 and parameters
0 < ε, γ, ζ < 1. Suppose Post1 and Post2 have posterior-sampling errors τ1, τ2 respectively for the
joint distributions (K, X) and (K, Z) sampled according to the following experiments
K ∼ π, X | K = k ∼ p_k^{⊗s1}, K ∼ π, Z | K = k ∼ S_k^{⊗s2}. Given copies of an unknown state |ψ_K⟩,
the algorithm performs the following steps. 1. […] Measure the first s1 copies in the computational
basis, obtaining the transcript X = (X1, …, X_{s1}). Set A := Post1(X). 2. […] prepare s2 independent
reference states, each at trace distance at most ζ from |ψ⁺_A⟩. 3. For each of the remaining s2
challenge copies, apply M to the challenge copy and a fresh reference state from Step 2. Record the
resulting transcript Z̃ = (Z̃1, …, Z̃_{s2}). 4. […] Set K′ := Post2(Z̃) and return K′." Here
`S_k := R_{ψ_k, p_k}` (54).

Corollary A.4 (p. 56): "A0 := L ln 2 + ln(8/δ), s2 := ⌈8A0/ε⌉, γ := δ²/(64 s2), s1 := ⌈2A0/γ⌉,
ζ := δ/(8 s2)."

**Formalization Note.** A randomized procedure on transcripts is a Markov kernel
`Post : Y → V → ℝ` (each `Post y` a distribution); its output is always a valid key. The reference
preparation is a map `a ↦ ρ_a` of density matrices (the same procedure is run independently for
each fresh reference), and the joint law of `(K, K′)` is computed exactly from the Born rule of `M`
on `|ψ_K⟩⟨ψ_K| ⊗ ρ_A`.
-/

noncomputable section

open scoped BigOperators

namespace NotMicrocrypt

/-- `Post` is a Markov kernel: every `Post y` is a probability distribution. -/
def IsKernel {Y V : Type} [Fintype V] (Post : Y → V → ℝ) : Prop := ∀ y, IsDist (Post y)

/-- **Definition A.1 (Posterior-sampling error).** For the finite joint law `J` of `(V, Y)`:
`TV((Y, Post(Y)), (Y, V)) ≤ τ`. -/
def PostErrLE {V Y : Type} [Fintype V] [Fintype Y] (J : V × Y → ℝ) (Post : Y → V → ℝ)
    (τ : ℝ) : Prop :=
  tv (fun p : Y × V => (∑ v, J (v, p.1)) * Post p.1 p.2) (fun p : Y × V => J (p.2, p.1)) ≤ τ

variable {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]

/-- `S_k = R_{ψ_k, p_k}` (54). -/
def selfLaw (ψ : X → ℂ) : Bool × Bool × X × X → ℝ := R ψ (basisDist ψ)

/-- The ideal joint law of `(K, X)`: `K ∼ π`, `X | K = k ∼ p_k^{⊗s1}`. -/
def jointBasis (π : κ → ℝ) (ψ : κ → X → ℂ) (s1 : ℕ) : κ × (Fin s1 → X) → ℝ := fun p =>
  π p.1 * prodDist (basisDist (ψ p.1)) s1 p.2

/-- The ideal joint law of `(K, Z)`: `K ∼ π`, `Z | K = k ∼ S_k^{⊗s2}`. -/
def jointSelf (π : κ → ℝ) (ψ : κ → X → ℂ) (s2 : ℕ) :
    κ × (Fin s2 → Bool × Bool × X × X) → ℝ := fun p =>
  π p.1 * prodDist (selfLaw (ψ p.1)) s2 p.2

/-- **The joint law of `(K, K′)` for the posterior learning algorithm** (pp. 53-54): `K ∼ π`,
`X ∼ p_K^{⊗s1}`, `A ∼ Post1(X)`, `Z̃_i` i.i.d. outcomes of `M` on `|ψ_K⟩⟨ψ_K| ⊗ ρ_A`,
`K′ ∼ Post2(Z̃)`. -/
def postLearnJoint (π : κ → ℝ) (ψ : κ → X → ℂ) (s1 s2 : ℕ) (Post1 : (Fin s1 → X) → κ → ℝ)
    (ρ : κ → Matrix X X ℂ) (Post2 : (Fin s2 → Bool × Bool × X × X) → κ → ℝ) : κ × κ → ℝ :=
  fun p => ∑ x : Fin s1 → X, π p.1 * prodDist (basisDist (ψ p.1)) s1 x *
    ∑ a : κ, Post1 x a * ∑ z : Fin s2 → Bool × Bool × X × X,
      prodDist (swapLaw (Matrix.kroneckerMap (· * ·) (proj (ψ p.1)) (ρ a))) s2 z * Post2 z p.2

/-- `A0 = L ln 2 + ln(8/δ)` (65). -/
def paramA0 (L : ℕ) (δ : ℝ) : ℝ := L * Real.log 2 + Real.log (8 / δ)

/-- `s2 = ⌈8 A0/ε⌉` (66). -/
def paramS2 (L : ℕ) (ε δ : ℝ) : ℕ := ⌈8 * paramA0 L δ / ε⌉₊

/-- `γ = δ²/(64 s2)` (67). -/
def paramGamma (L : ℕ) (ε δ : ℝ) : ℝ := δ ^ 2 / (64 * paramS2 L ε δ)

/-- `s1 = ⌈2 A0/γ⌉` (68). -/
def paramS1 (L : ℕ) (ε δ : ℝ) : ℕ := ⌈2 * paramA0 L δ / paramGamma L ε δ⌉₊

/-- `ζ = δ/(8 s2)` (69). -/
def paramZeta (L : ℕ) (ε δ : ℝ) : ℝ := δ / (8 * paramS2 L ε δ)

end NotMicrocrypt


