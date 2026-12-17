-- Prove2me | Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
-- name    : OptCorrEqEFG_CorrEq
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:02.98726+00:00
-- url     : https://prove2.me/theorems/28459f76-45a1-5190-b5f1-bc204ea3e574
-- title:
--   The six correlated equilibria NFCE, NFCCE, EFCE, EFCCE, AFCE, AFCCE
-- statement:
--   Let $\mu$ be a correlation plan (Appendix B).
--
--   1. **NFCE**: for every player $i$ and $\sigma_i,\beta\in\Sigma_i$, $\mathbb E_\mu(U_i\mid\sigma_i)\ge\mathbb E_\mu(U_i\mid\sigma_i\rightsquigarrow\beta)$.
--   2. **NFCCE**: for every $i$ and $\beta\in\Sigma_i$, $\mathbb E_\mu(U_i)\ge\mathbb E_\mu(U_i\mid\rightsquigarrow\beta)$.
--   3. **EFCE**: for every $i$, $I\in\mathcal I_i$, $a\in A(I)$ and partial strategy $\beta$ defined exactly on $\{J\in\mathcal I_i: I\preceq J\}$, $\mathbb E_\mu(U_i\mid I,a)\ge\mathbb E_\mu(U_i\mid (I,a)\rightsquigarrow\beta)$.
--   4. **EFCCE**: for every $i$, $I$, such $\beta$, $\mathbb E_\mu(U_i\mid I)\ge\mathbb E_\mu(U_i\mid I\rightsquigarrow\beta)$.
--   5. **AFCE**: as EFCE with $\beta=\{I\mapsto a'\}$, $a,a'\in A(I)$.
--   6. **AFCCE**: as EFCCE with $\beta=\{I\mapsto a'\}$.
--
--   Here the conditional expectations are those of (4)–(6): the conditioning event is "player $i$ is recommended $\sigma_i$", "the play reaches $I$" or "the play reaches $I$ and $a$ is recommended there"; the deviating side counts the leaves reached by $\boldsymbol\sigma[\beta]$.
--
--   **Formalization Note** Both sides of each inequality have the same denominator (the probability of the conditioning event); every inequality is stated multiplied out by it. This is equivalent when the event has positive probability; when it has probability $0$ the paper's quotients are undefined and both multiplied-out sides are $0$.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Appendix B, pp. 25–27

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# The six correlated-equilibrium notions: NFCE, NFCCE, EFCE, EFCCE, AFCE, AFCCE

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Appendix B (pp. 25–27).

**Formalization Note.** Every inequality of Appendix B compares two conditional expectations
with the *same* conditioning event, hence the same denominator (`Σ_{𝝈'} μ(𝝈') 𝟙_{𝝈'}[α]` for
NFCE, `D_μ(I, a)` of (4) for EFCE and AFCE, `D_μ(I)` for EFCCE and AFCCE). Each inequality is
stated multiplied out by that denominator: it is equivalent to the paper's inequality when the
denominator is positive, and when it is `0` the paper's conditional expectations are undefined
(`0/0`) while both multiplied-out sides are `0`. The deviation strategies are those of the
paper: a full strategy `β ∈ Σ_i` (NFCE, NFCCE); a partial strategy defined exactly on
`{J ∈ 𝓘_i | I ⪯ J}` (EFCE, EFCCE), given by the values of a full strategy `β` on that set; and
`β = {I ↦ a'}` (AFCE, AFCCE), which changes the recommendation at `I` only.
-/

namespace EFG

variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

/-- **NFCE** (Appendix B.1, p. 26): for every player `i` and all `σ_i, β ∈ Σ_i`,
`E_μ(U_i | σ_i) ≥ E_μ(U_i | σ_i ⇝ β)`, multiplied out by `Σ_{𝝈'} μ(𝝈') 𝟙_{𝝈'}[σ_i]`. -/
def IsNFCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (α β : G.Strat i),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * ind (σ i = α) * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i β) v) ≤
      ∑ σ, ∑ v ∈ G.leaves, μ σ * ind (σ i = α) * G.chanceProb v * G.util v i *
        ind (G.ProfCons σ v)

/-- **NFCCE** (Appendix B.1, p. 26): for every player `i` and every `β ∈ Σ_i`,
`E_μ(U_i) ≥ E_μ(U_i | ⇝ β)`. -/
def IsNFCCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (β : G.Strat i),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i β) v) ≤ G.expPay μ i

/-- **EFCE** (Appendix B.2, p. 27, with (4) and (6)): for every player `i`, information set
`I ∈ 𝓘_i`, recommended action `a ∈ A(I)` and deviation `β ∈ Σ_i^{I⪯}`,
`E_μ(U_i | I, a) ≥ E_μ(U_i | (I, a) ⇝ β)`, multiplied out by `D_μ(I, a)`. -/
def IsEFCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)) (β : G.Strat i),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i (G.override (σ i) β (G.InfoPrec i I.val))) v) *
        ind (σ i I = a) * ind (G.BelowInfo i I.val v) ≤
      ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) *
        ind (σ i I = a) * ind (G.BelowInfo i I.val v)

/-- **EFCCE** (Appendix B.2, p. 27, with (5)): for every player `i`, information set `I ∈ 𝓘_i`
and deviation `β ∈ Σ_i^{I⪯}`, `E_μ(U_i | I) ≥ E_μ(U_i | I ⇝ β)`, multiplied out by `D_μ(I)`. -/
def IsEFCCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (β : G.Strat i),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i (G.override (σ i) β (G.InfoPrec i I.val))) v) *
        ind (G.BelowInfo i I.val v) ≤
      ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) *
        ind (G.BelowInfo i I.val v)

/-- **AFCE** (Appendix B.3, p. 27): for every player `i`, information set `I ∈ 𝓘_i` and
actions `a, a' ∈ A(I)`, with `β = {I ↦ a'}`, `E_μ(U_i | I, a) ≥ E_μ(U_i | (I, a) ⇝ β)`,
multiplied out by `D_μ(I, a)`. -/
def IsAFCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a a' : Fin (G.numAct i I.val)),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i (Function.update (σ i) I a')) v) *
        ind (σ i I = a) * ind (G.BelowInfo i I.val v) ≤
      ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) *
        ind (σ i I = a) * ind (G.BelowInfo i I.val v)

/-- **AFCCE** (Appendix B.3, p. 27): for every player `i`, information set `I ∈ 𝓘_i` and action
`a' ∈ A(I)`, with `β = {I ↦ a'}`, `E_μ(U_i | I) ≥ E_μ(U_i | I ⇝ β)`, multiplied out by
`D_μ(I)`. -/
def IsAFCCE (μ : G.Prof → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a' : Fin (G.numAct i I.val)),
    ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i *
        ind (G.ProfCons (G.deviate σ i (Function.update (σ i) I a')) v) *
        ind (G.BelowInfo i I.val v) ≤
      ∑ σ, ∑ v ∈ G.leaves, μ σ * G.chanceProb v * G.util v i * ind (G.ProfCons σ v) *
        ind (G.BelowInfo i I.val v)

end EFG

end OptCorrEqEFG


