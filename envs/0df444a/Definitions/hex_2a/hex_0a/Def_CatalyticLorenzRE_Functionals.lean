-- Prove2me | Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
-- name    : CatalyticLorenzRE_Functionals
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:43.519565+00:00
-- url     : https://prove2.me/theorems/2a0a4603-75ee-584c-8f12-35ef0d242341
-- title:
--   Divergence properties: QLD (Def. 2), Lorenz continuity (Def. 3), envelopes (16), catalytic monotonicity (Def. 5, Rem. 8, App. E b), associated entropy (26)-(29), Umegaki entropy (3)
-- statement:
--   Properties of functionals $\mathbb D:\text{pairs}\to\mathbb R$ and classical divergences $\mathbb D_{\rm cl}:\text{classical pairs}\to\mathbb R$ (only their values on pairs with the support condition, resp. finite classical pairs, enter).
--
--   * QLD (Definition 2): $A\succ_L B\Rightarrow\mathbb D(A)\ge\mathbb D(B)$. Catalytic Lorenz monotonicity (Definition 5): $A\succ^*_L B\Rightarrow\mathbb D(A)\ge\mathbb D(B)$; its variant for full-rank qubit catalysts (Remark 8) and for comparisons with at least one classical endpoint (App. E b).
--   * Classical restriction $X\mapsto\mathbb D(\operatorname{diag}p,\operatorname{diag}q)$. Lorenz continuity (Definition 3): for each $R\ge1$, uniform continuity on $L_R$, uniformly over alphabet sizes, w.r.t. $\|h_X-h_Y\|_\infty$.
--   * Monotonicity under classical relative majorization and under the classical Lorenz order; extension $\mathbb D(\operatorname{diag}p,\operatorname{diag}q)=\mathbb D_{\rm cl}(p,q)$; the value sets and the envelopes $\sup\{\mathbb D_{\rm cl}(X):A\succ_L X\}$, $\inf\{\mathbb D_{\rm cl}(X):X\succ_L A\}$ (16).
--   * Associated entropy $\mathbb H(p)=\log_2 d-\mathbb D(p\|u_d)$ (27); expansibility on uniform distributions $\mathbb H(u_k\oplus0_m)=\mathbb H(u_k)$, $k\ge1$ (29); full expansibility $\mathbb H(p\oplus0_m)=\mathbb H(p)$; additivity on independent classical / quantum pairs.
--   * Umegaki relative entropy in bits $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log_2\rho-\log_2\sigma)$ (3).
--
--   **Formalization Note** The envelopes use real `sSup`/`sInf`; theorem statements use `IsLUB`/`IsGLB` on the value sets as well, so no junk value is relied on. Matrix logarithms use the functional calculus with $\ln0=0$ (logarithm on the support).
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, (3), p. 2; Definition 2, p. 3; Definition 3, (16), p. 4; Definition 5, (26)-(29), Definition 6, p. 5

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs

open Matrix
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-!
# Properties of divergence functionals; Umegaki relative entropy

Gour, arXiv:2607.01712v4: (3) p. 2; Definition 2 p. 3; Definition 3, (16) p. 4;
Definition 5, (26)-(29), Definition 6 p. 5; Remark 8, Corollary 9 p. 6; App. E b p. 31.

A functional `𝔻` on finite-dimensional pairs is a map `Pair → ℝ`; only its values on pairs with
`Pair.IsQ` (states with `supp ρ ⊆ supp σ`) enter any statement. A classical divergence is a map
`CPair → ℝ`; only its values on finite classical pairs enter. The classical restriction of `𝔻` is
`restr 𝔻 X = 𝔻 (diag p, diag q)`.
-/

/-- Quantum Lorenz divergence (QLD), Definition 2: `A ≻_L B ⟹ 𝔻(A) ⩾ 𝔻(B)`. -/
def IsQLD (D : Pair → ℝ) : Prop :=
  ∀ A B : Pair, A.IsQ → B.IsQ → LorenzGE A B → D B ≤ D A

/-- Catalytic Lorenz monotonicity, Definition 5: `A ≻*_L B ⟹ 𝔻(A) ⩾ 𝔻(B)`. -/
def IsCatMono (D : Pair → ℝ) : Prop :=
  ∀ A B : Pair, A.IsQ → B.IsQ → CatLorenzGE A B → D B ≤ D A

/-- Catalytic Lorenz monotonicity for full-rank qubit catalysts only (Remark 8):
`A ⊗ (τ,ω) ≻_L B ⊗ (τ,ω)` with `τ, ω` positive definite `2 × 2` states gives `𝔻(A) ⩾ 𝔻(B)`. -/
def IsCatMonoQubit (D : Pair → ℝ) : Prop :=
  ∀ A B : Pair, A.IsQ → B.IsQ → ∀ τ ω : Matrix (Fin 2) (Fin 2) ℂ, IsFullRankQubit τ ω →
    LorenzGE (A.tensor (qubitPair τ ω)) (B.tensor (qubitPair τ ω)) → D B ≤ D A

/-- Catalytic Lorenz monotonicity imposed only on comparisons with at least one classical
(diagonal) endpoint (Appendix E b). -/
def IsCatMonoClassicalEndpoint (D : Pair → ℝ) : Prop :=
  ∀ A B : Pair, A.IsQ → B.IsQ → (A.IsClassical ∨ B.IsClassical) → CatLorenzGE A B → D B ≤ D A

/-- The classical restriction `X ↦ 𝔻(diag p, diag q)`. -/
noncomputable def restr (D : Pair → ℝ) : CPair → ℝ := fun X => D X.toPair

/-- Lorenz continuity, Definition 3: for each finite `R ⩾ 1`, `𝔻` is uniformly continuous on
`L_R` (all alphabet sizes at once) with respect to `(X, Y) ↦ ‖h_X - h_Y‖∞`. The modulus may
depend on `R`. -/
def LorenzCont (D : CPair → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ X Y : CPair, X.InLR R → Y.InLR R →
    UnifClose X.curve Y.curve δ → |D X - D Y| ≤ ε

/-- Monotone under classical relative majorization (classical DPI), on finite classical pairs. -/
def ClassRelMajMono (D : CPair → ℝ) : Prop :=
  ∀ X Y : CPair, X.IsFin → ClassRelMaj X Y → D Y ≤ D X

/-- Monotone under the classical Lorenz order (the guessing order (2) of the diagonal pairs),
across alphabet sizes, on finite classical pairs. -/
def ClassLorenzMono (D : CPair → ℝ) : Prop :=
  ∀ X Y : CPair, X.IsFin → Y.IsFin → LorenzGE X.toPair Y.toPair → D Y ≤ D X

/-- `𝔻` extends the classical divergence `𝔻_cl`: `𝔻(diag p, diag q) = 𝔻_cl(p, q)` on every
finite classical pair. -/
def Extends (D : Pair → ℝ) (Dcl : CPair → ℝ) : Prop :=
  ∀ X : CPair, X.IsFin → D X.toPair = Dcl X

/-- The set whose supremum is the lower envelope (16): `{𝔻_cl(X) : A ≻_L X}`, `X` finite
classical. -/
def lowerSet (Dcl : CPair → ℝ) (A : Pair) : Set ℝ :=
  {v | ∃ X : CPair, X.IsFin ∧ LorenzGE A X.toPair ∧ v = Dcl X}

/-- The set whose infimum is the upper envelope (16): `{𝔻_cl(X) : X ≻_L A}`, `X` finite
classical. -/
def upperSet (Dcl : CPair → ℝ) (A : Pair) : Set ℝ :=
  {v | ∃ X : CPair, X.IsFin ∧ LorenzGE X.toPair A ∧ v = Dcl X}

/-- The lower envelope `sup{𝔻_cl(X) : A ≻_L X}` of (16). -/
noncomputable def lowerEnv (Dcl : CPair → ℝ) (A : Pair) : ℝ := sSup (lowerSet Dcl A)

/-- The upper envelope `inf{𝔻_cl(X) : X ≻_L A}` of (16). -/
noncomputable def upperEnv (Dcl : CPair → ℝ) (A : Pair) : ℝ := sInf (upperSet Dcl A)

/-- The associated entropy (27) of a classical divergence: `ℍ(p) = log₂ d - 𝔻(p‖u_d)`, with
`d` the number of components of `p`. -/
noncomputable def assocEntropy (D : CPair → ℝ) (d : ℕ) (p : Fin d → ℝ) : ℝ :=
  Real.logb 2 d - D ⟨d, p, unif d⟩

/-- Expansibility on uniform distributions, Definition 6 / (29):
`ℍ(u_k ⊕ 0_m) = ℍ(u_k)` for all `k ⩾ 1` and `m ∈ ℕ`. -/
def ExpansibleUnif (D : CPair → ℝ) : Prop :=
  ∀ k m : ℕ, 1 ≤ k →
    assocEntropy D (k + m) (Fin.append (unif k) (fun _ : Fin m => (0 : ℝ))) =
      assocEntropy D k (unif k)

/-- Expansibility for every distribution: `ℍ(p ⊕ 0_m) = ℍ(p)` for every probability vector `p`. -/
def Expansible (D : CPair → ℝ) : Prop :=
  ∀ (d m : ℕ) (p : Fin d → ℝ), IsProb p →
    assocEntropy D (d + m) (Fin.append p (fun _ : Fin m => (0 : ℝ))) = assocEntropy D d p

/-- Additivity on independent classical pairs: `𝔻(X ⊗ Y) = 𝔻(X) + 𝔻(Y)` for finite classical
`X, Y`. -/
def IsAdditiveCl (D : CPair → ℝ) : Prop :=
  ∀ X Y : CPair, X.IsFin → Y.IsFin → D (X.tensor Y) = D X + D Y

/-- Additivity on independent quantum pairs: `𝔻(A ⊗ B) = 𝔻(A) + 𝔻(B)`. -/
def IsAdditive (D : Pair → ℝ) : Prop :=
  ∀ A B : Pair, A.IsQ → B.IsQ → D (A.tensor B) = D A + D B

/-- Umegaki relative entropy in bits, eq. (3): `D(ρ‖σ) = Tr ρ (log₂ ρ - log₂ σ)
= (Tr ρ ln ρ - Tr ρ ln σ) / ln 2`. Logarithms of matrices are taken on their supports
(`Real.log 0 = 0`), the convention under which `D` is finite for `supp ρ ⊆ supp σ`. -/
noncomputable def umegaki (A : Pair) : ℝ :=
  ((A.ρ * cfc Real.log A.ρ).trace.re - (A.ρ * cfc Real.log A.σ).trace.re) / Real.log 2

end CatalyticLorenzRE


