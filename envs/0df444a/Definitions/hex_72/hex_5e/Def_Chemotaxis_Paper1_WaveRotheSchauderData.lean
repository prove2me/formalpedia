-- Prove2me | Definitions.hex_72.hex_5e.Def_Chemotaxis_Paper1_WaveRotheSchauderData
-- name    : Chemotaxis_Paper1_WaveRotheSchauderData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:06.321099+00:00
-- url     : https://prove2.me/theorems/725e35bb-9a7c-57d7-82e0-ff3069ac465b
-- title:
--   Pointwise Compactness and Continuous Dependence of the Frozen Drift
-- statement:
--   The pointwise selection input concerns a sequence $(g_n)$ of real-valued functions on $\mathbb R$ with $|g_n(x)|\le B$ and $|g_n(x)-g_n(y)|\le\Lambda|x-y|$ for every $n$ and every $x,y\in\mathbb R$. There exist a strictly increasing sequence of indices $(n_j)$ and a function $g\colon\mathbb R\to\mathbb R$ such that
--   $$
--   g_{n_j}(x)\longrightarrow g(x)\quad(x\in\mathbb R),\qquad |g(x)-g(y)|\le\Lambda|x-y|\quad(x,y\in\mathbb R).
--   $$
--   A separate continuous dependence assumption is that if every $u_n$ and $u$ lies in the wave trap and $u_n\to u$ uniformly on each compact subset of $\mathbb R$, then the derivatives $V_{u_n}'$ of the frozen elliptic responses converge to $V_u'$ uniformly on each compact subset of $\mathbb R$.
--
--   The selection input supplies pointwise subsequential compactness with preservation of the Lipschitz bound. The continuous dependence assumption specifies the convergence required of the frozen chemotactic drift when the input profiles converge locally uniformly.
-- source:
--   Chemotaxis/Paper1/WaveRotheSchauderData.lean, lines 125-203, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **Named pointwise Helly selection input.**
From a sequence `gs : ℕ → ℝ → ℝ` of functions sharing the uniform Lipschitz
bound `Λ` and a uniform pointwise sup-bound `B`, a subsequence converges
*pointwise* to a limit `g` which inherits the Lipschitz bound `Λ`.  This is the
classical Helly selection theorem (Cantor diagonal over `ℚ` + equicontinuity);
it is the only combinatorial kernel of the compactness field and is carried as a
satisfiable hypothesis. -/
def HellyPointwiseSelection (Λ : ℝ) : Prop :=
  ∀ gs : ℕ → ℝ → ℝ,
    (∀ k, ∀ x y, |gs k x - gs k y| ≤ Λ * |x - y|) →
    (∀ k x, |gs k x| ≤ Λ) →
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        ∃ g : ℝ → ℝ,
          (∀ x, Tendsto (fun n => gs (subseq n) x) atTop (𝓝 (g x))) ∧
          (∀ x y, |g x - g y| ≤ Λ * |x - y|)
/-- **(A) Named UNCOMMITTED sub-lemma — continuous dependence of `V_u'` on `u`.**
If `u_n → u` locally uniformly with all `u_n, u` trapped, then the frozen drifts
`V_{u_n}' = deriv (frozenElliptic p u_n)` converge to `V_u'` locally uniformly.
This is the deep elliptic continuous-dependence statement; it is NOT committed in
Paper1 (only the spatial continuity/tendsto of `frozenElliptic` for fixed `u`
is).  Carried as a satisfiable hypothesis. -/
def FrozenEllipticDerivDependence (p : CMParams) (trap : (ℝ → ℝ) → Prop) : Prop :=
  ∀ (seq : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
    (∀ n, trap (seq n)) → trap u →
      LocallyUniformConverges seq u →
        LocallyUniformConverges
          (fun n => deriv (frozenElliptic p (seq n)))
          (deriv (frozenElliptic p u))
end Chemotaxis.Paper1
end
end


