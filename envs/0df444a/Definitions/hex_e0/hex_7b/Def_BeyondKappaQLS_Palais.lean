-- Prove2me | Definitions.hex_e0.hex_7b.Def_BeyondKappaQLS_Palais
-- name    : BeyondKappaQLS_Palais
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:10.557959+00:00
-- url     : https://prove2.me/theorems/e07ba05f-c8ba-5815-94b4-a81913049f00
-- title:
--   The Palais matrix, the truncated state $|b_{\mathrm{eff}}\rangle$ and the oracle $O_{b_{\mathrm{eff}}}$
-- statement:
--   - **Palais matrix** (Eq. (73)): $V=I-2|w\rangle\langle w|+2|b_1\rangle\langle b_0|$ with $|w\rangle=(|b_0\rangle+|b_1\rangle)/\||b_0\rangle+|b_1\rangle\|$.
--   - **Truncated initial state** (Eq. (77)): $|b_{\mathrm{eff}}\rangle=\Pi_{\mathrm{left},[\alpha^{-1},1]}|b\rangle/\|\Pi_{\mathrm{left},[\alpha^{-1},1]}|b\rangle\|$ for a parameter $\alpha$ (the paper's $\alpha_{\kappa_{\mathrm{eff}}}$).
--   - **Truncated oracle** (Corollary 6): $O_{b_{\mathrm{eff}}}=V O_b$ with $V$ the Palais matrix of $|b\rangle,|b_{\mathrm{eff}}\rangle$, and $O_{b_{\mathrm{eff}}}=O_b$ when $|b_{\mathrm{eff}}\rangle=|b\rangle$ (the paper's convention in the proof of Corollary 6).
--
--   **Formalization Note** The Palais matrix is the explicit formula (73). That it is the unique unitary of determinant $+1$ rotating $|b_0\rangle$ to $|b_1\rangle$ and fixing $\mathrm{Span}^\perp$ is Lemma 5. Corollary 6 states that $|b\rangle,|b_{\mathrm{eff}}\rangle$ satisfy its hypotheses when they differ.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 5 Eq. (73) (p. 24), Corollary 6 Eq. (77) (p. 25)

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

set_option autoImplicit false

/-!
The Palais matrix, the effectively truncated initial state `|b_eff⟩` and the truncated
state-preparation oracle `O_{b_eff}` (A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system
solver beyond the condition number*, arXiv:2607.07691v2, Lemma 5, Eq. (73), p. 24; Corollary 6,
Eq. (77), p. 25).
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Palais matrix** `V = I − 2|w⟩⟨w| + 2|b₁⟩⟨b₀|` with `|w⟩ = (|b₀⟩ + |b₁⟩)/‖|b₀⟩ + |b₁⟩‖`
(arXiv:2607.07691v2, Lemma 5, Eq. (73), p. 24). -/
def palais (b₀ b₁ : n → ℂ) : Matrix n n ℂ :=
  1 - (2 : ℂ) • ketBra (normalize (b₀ + b₁)) (normalize (b₀ + b₁)) + (2 : ℂ) • ketBra b₁ b₀

/-- The effectively truncated initial state
`|b_eff⟩ = Π_left,[α⁻¹,1] |b⟩ / ‖Π_left,[α⁻¹,1] |b⟩‖` for a parameter `α` (the paper's
`α_κeff`, an upper bound on `κ_eff`) (arXiv:2607.07691v2, Corollary 6, Eq. (77), p. 25). -/
def bEff (A : Matrix n n ℂ) (b : n → ℂ) (α : ℝ) : n → ℂ :=
  normalize (svProjLeft A (Set.Icc α⁻¹ 1) *ᵥ b)

/-- The truncated state-preparation oracle `O_{b_eff} = V O_b` of Corollary 6
(arXiv:2607.07691v2, p. 25), where `V` is the Palais matrix rotating `|b⟩` to `|b_eff⟩`; by the
paper's convention (proof of Corollary 6, p. 25) `O_{b_eff} = O_b` when `|b_eff⟩ = |b⟩`. -/
def obEff (A : Matrix n n ℂ) (b : n → ℂ) (α : ℝ) (Ob : Matrix n n ℂ) : Matrix n n ℂ :=
  open Classical in
  if bEff A b α = b then Ob else palais b (bEff A b α) * Ob

end BeyondKappaQLS


