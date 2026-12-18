-- Prove2me | Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms
-- name    : KIIDEdgeMatch_Core_Algorithms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.369797+00:00
-- url     : https://prove2.me/theorems/7a8ac425-d90c-51fc-a8fd-1c94190fbfc5
-- title:
--   Greedy, Suggested Matching and Boosted Suggested Matching
-- statement:
--   All three algorithms are deterministic; in round $k\in\{1,\dots,m\}$ the arriving edge $e_k$ is selected only if both its endpoints are unmatched, and:
--
--   - **Greedy** selects every such $e_k$.
--   - **Suggested Matching** fed with a maximum matching $M^*$ selects $e_k$ iff moreover $e_k\in M^*$.
--   - **Boosted Suggested Matching** with parameter $\rho$: if $k \le \rho m$ select $e_k$ iff $e_k\in M^*$; if $k > \rho m$ select $e_k$. $\mathrm{BSM}(\epsilon, \rho_0)$ first computes $\mathrm{LP}^*$ and sets $\rho = 1$ if $\mathrm{LP}^* < (1-\epsilon)\,n$ and $\rho = \rho_0$ otherwise.
--
--   For the analysis of Section 3 a realization of a rule is also run on any finite arrival list $K$, with a set $X$ of vertices labelled matched at the start: `greedySet X K` is the set of edges Greedy selects ($X = \emptyset$: the *unconstrained* Greedy), and $g = |\,\text{greedySet}\ \emptyset\ K\,|$.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Greedy p. 8 (PDF 9); Suggested Matching p. 10 (PDF 11); Boosted Suggested Matching pp. 10–11 (PDF 11–12)

import Mathlib
import Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
import Definitions.hex_55.hex_94.Def_KIIDEdgeMatch_Core_NaturalLP

namespace KIIDEdgeMatch

open Classical

noncomputable section

/-- The deterministic online algorithm that, in round `k` (1-based), selects the arriving edge `e_k`
exactly when `allowed k e_k` holds (and, as for every online algorithm, both endpoints of `e_k` are
unmatched). -/
def ruleAlg {E : Type*} (allowed : ℕ → E → Prop) : OnlineAlg E where
  prob h e := if allowed (h.length + 1) e then 1 else 0
  prob_nonneg h e := by split_ifs <;> norm_num
  prob_le_one h e := by split_ifs <;> norm_num

/-- **Greedy** (arXiv:2606.16537v1, §2.1, p. 8, PDF 9): in round `k ∈ {1, …, m}`, select `e_k` if
both endpoints of `e_k` are unmatched. -/
def greedyAlg {E : Type*} : OnlineAlg E := ruleAlg fun _ _ => True

/-- **Suggested Matching** fed with (the indicator solution of) a maximum matching `M*`
(§2.2, p. 10, PDF 11): in round `k`, select `e_k` if `e_k ∈ M*` and both endpoints of `e_k` are
unmatched. -/
def suggestedAlg {E : Type*} (M : Finset E) : OnlineAlg E := ruleAlg fun _ e => e ∈ M

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- **Boosted Suggested Matching with a fixed parameter `ρ`** (§3, p. 11, PDF 12): in round
`k ∈ {1, …, m}`, (1) if `k ≤ ρ·m`, select `e_k` if `e_k ∈ M*` and both endpoints are unmatched;
(2) if `k > ρ·m`, select `e_k` if both endpoints of `e_k` are unmatched. -/
def bsmFixedAlg (M : Finset E) (ρ : ℝ) : OnlineAlg E :=
  ruleAlg fun k e => (k : ℝ) ≤ ρ * G.m → e ∈ M

/-- The adaptive choice of `ρ` in Boosted Suggested Matching (§3, pp. 10–11, PDF 11–12): `ρ = 1`
if `LP* < (1 − ϵ)·n` (the algorithm degenerates to Suggested Matching), and `ρ = ρ₀` otherwise. -/
def bsmRho (ϵ ρ₀ : ℝ) : ℝ := if G.LPstar < (1 - ϵ) * G.nu then 1 else ρ₀

/-- **Boosted Suggested Matching** `BSM(ϵ, ρ₀)` fed with the maximum matching `M*` (§3, pp. 10–11,
PDF 11–12): compute `LP*` offline, choose `ρ = G.bsmRho ϵ ρ₀`, then run `bsmFixedAlg M* ρ`. -/
def bsmAlg (M : Finset E) (ϵ ρ₀ : ℝ) : OnlineAlg E := G.bsmFixedAlg M (G.bsmRho ϵ ρ₀)

/-- `e` can be selected when the vertices `X` and the endpoints of the edges of `M` are matched. -/
def FreeFor (X : Set V) (M : Finset E) (e : E) : Prop :=
  ∀ v ∈ G.ends e, v ∉ X ∧ v ∉ G.verts M

/-- One realization of a deterministic rule algorithm: run on the arrival list `K`, the first element
of `K` arriving in round `k`, with the vertices of `X` labelled matched at the start and the edges
of `M` already selected; in each round the arriving edge is selected iff `allowed` holds for it and
both its endpoints are unmatched. Returns the set of selected edge types. -/
def runFrom (allowed : ℕ → E → Prop) (X : Set V) : ℕ → List E → Finset E → Finset E
  | _, [], M => M
  | k, e :: K, M =>
      runFrom allowed X (k + 1) K (if allowed k e ∧ G.FreeFor X M e then insert e M else M)

/-- The edges selected by **Greedy** on the finite arrival sequence `K` when the vertices in `X`
are labelled matched at the start (§3.1 and Appendix B, PDF 12 and 24). `X = ∅` is the
*unconstrained* Greedy of Section 3. -/
def greedySet (X : Set V) (K : List E) : Finset E := G.runFrom (fun _ _ => True) X 1 K ∅

/-- `g(k)` for one realization: the number of edges unconstrained Greedy has matched after running on
the arrival sequence `K` (here `k = K.length`) (§3.1, p. 11, PDF 12). -/
def gCount (K : List E) : ℕ := (G.greedySet ∅ K).card

end TypeGraph

end

end KIIDEdgeMatch


